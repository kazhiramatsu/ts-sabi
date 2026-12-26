import JavaScriptClient

/- Consecutive rounds of an adaptive client, each evaluated against the
   emitted module. Batches has no limit on rounds or calls and does not
   consult either the rank or the contracts. -/
namespace Source.JavaScript
open Comparison Scalar Coverage Client

variable {ts js : List Nat} {ds : List Decl} {v : Version}
    {c : Client} {output : Kind} {events : History} {y : Datum} {goal : Property}

theorem Agrees.observed (a : Agrees ts js ds) (correct : Source.TypedProgram ts)
    (proof : Ensures ⟨ts, ds⟩ output c goal) (ran : Executed ⟨ts, ds⟩ js c events y) :
    Inputs [output] [y] ∧ Trace ⟨ts, ds⟩ c events y ∧ goal events y := by
  obtain ⟨vs, x, actual, valid, trace, holds⟩ := a.property correct proof.with_trace
  have same := Option.some.inj (actual.symm.trans (executed_iff.mp ran))
  cases same
  exact ⟨valid, trace, holds⟩

theorem Executed.bind {f : Datum → Client} {vs ws : History} {x : Datum}
    (first : Executed v js c vs x) (second : Executed v js (f x) ws y) :
    Executed v js (c.bind f) (vs ++ ws) y := by
  induction first with
  | done => exact second
  | ask reply _ ih => exact .ask reply (ih second)

variable {σ : Type}

inductive Batches (v : Version) (js : List Nat) (m : Iteration σ) :
    σ → History → Nat → σ → Prop where
  | nil {s : σ} : Batches v js m s [] 0 s
  | more {s t : σ} {vs ws : History} {x : Datum} {rounds : Nat}
      (live : m.active s = true) (batch : Executed v js (m.body s) vs x)
      (tail : Batches v js m (m.next s x) ws rounds t) :
      Batches v js m s (vs ++ ws) (rounds + 1) t

variable {m : Iteration σ} {inv : History → σ → Prop} {budget : σ → Nat}
    {prior : History} {s t : σ} {rounds : Nat}

-- Every actual prefix is admitted by the contracts. With a false final
-- test this very prefix, including all recorded answers, is exactly an
-- execution of the well-founded client.
theorem Batches.correspond (a : Agrees ts js ds) (correct : Source.TypedProgram ts)
    (rule : m.Rule ⟨ts, ds⟩ output inv budget) (initial : inv prior s)
    (path : Batches ⟨ts, ds⟩ js m s events rounds t) :
    m.Steps ⟨ts, ds⟩ s events rounds t ∧
      (m.active t = false → Executed ⟨ts, ds⟩ js (m.client s) events (m.finish t)) := by
  induction path generalizing prior with
  | nil =>
    refine ⟨.nil, fun stopped => ?_⟩
    rw [Iteration.client, ite_eq_right (by simp [stopped])]
    exact .done _
  | more live batch _ ih =>
    obtain ⟨_, step⟩ := rule.more _ _ initial live
    obtain ⟨_, trace, kept, decrease, _⟩ := a.observed correct step batch
    obtain ⟨steps, complete⟩ := ih kept
    refine ⟨.more live trace steps, fun stopped => ?_⟩
    rw [Iteration.client, ite_eq_left live]
    apply batch.bind
    rw [dite_eq_left decrease]
    exact complete stopped

theorem Batches.bounds (a : Agrees ts js ds) (correct : Source.TypedProgram ts)
    (rule : m.Rule ⟨ts, ds⟩ output inv budget) (initial : inv prior s)
    (path : Batches ⟨ts, ds⟩ js m s events rounds t) :
    inv (prior ++ events) t ∧ rounds + m.rank t ≤ m.rank s ∧
      events.length + budget t ≤ budget s :=
  (path.correspond a correct rule initial).1.bounds ⟨correct, a.read⟩ rule initial

-- Construct the terminal path using the rank decrease supplied by the
-- original contract proof. Its length depends on the observed answers.
theorem Agrees.terminates (a : Agrees ts js ds) (correct : Source.TypedProgram ts)
    (rule : m.Rule ⟨ts, ds⟩ output inv budget) (initial : inv prior s) :
    ∃ vs n u, Batches ⟨ts, ds⟩ js m s vs n u ∧ m.active u = false := by
  induction s using (measure m.rank).wf.induction generalizing prior with
  | h s ih =>
    cases live : m.active s with
    | false => exact ⟨[], 0, s, .nil, live⟩
    | true =>
      obtain ⟨_, step⟩ := rule.more _ _ initial live
      obtain ⟨vs, x, ran, _, kept, decrease, _⟩ := a.property correct step
      obtain ⟨ws, n, u, rest, stopped⟩ := ih _ decrease kept
      exact ⟨vs ++ ws, n + 1, u, .more live (executed_iff.mpr ran) rest, stopped⟩

theorem Agrees.iteration (a : Agrees ts js ds) (correct : Source.TypedProgram ts)
    (rule : m.Rule ⟨ts, ds⟩ output inv budget) (initial : inv prior s) :
    ∃ vs n u, run ⟨ts, ds⟩ js (m.client s) = some (vs, m.finish u) ∧
      Batches ⟨ts, ds⟩ js m s vs n u ∧ Inputs [output] [m.finish u] ∧
      inv (prior ++ vs) u ∧ m.active u = false ∧
      n + m.rank u ≤ m.rank s ∧ vs.length + budget u ≤ budget s := by
  obtain ⟨vs, n, u, path, stopped⟩ := a.terminates correct rule initial
  obtain ⟨steps, executed⟩ := path.correspond a correct rule initial
  obtain ⟨last, bound⟩ := steps.bounds ⟨correct, a.read⟩ rule initial
  exact ⟨vs, n, u, executed_iff.mp (executed stopped), path, rule.stop _ _ last stopped,
    last, stopped, bound⟩

theorem Agrees.iteration_iff (a : Agrees ts js ds) (correct : Source.TypedProgram ts)
    (rule : m.Rule ⟨ts, ds⟩ output inv budget) (initial : inv prior s) :
    run ⟨ts, ds⟩ js (m.client s) = some (events, y) ↔
      ∃ n u, Batches ⟨ts, ds⟩ js m s events n u ∧ m.active u = false ∧ y = m.finish u := by
  constructor
  · intro ran
    obtain ⟨_, n, u, actual, path, _, _, stopped, _⟩ := a.iteration correct rule initial
    cases Option.some.inj (actual.symm.trans ran)
    exact ⟨n, u, path, stopped, rfl⟩
  · rintro ⟨n, u, path, stopped, rfl⟩
    exact executed_iff.mp ((path.correspond a correct rule initial).2 stopped)

end Source.JavaScript
