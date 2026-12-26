import ClientRules
import RefinedClient

/- Iteration with a state-dependent test. Each round may itself branch on
   replies and perform several calls. The invariant can mention all calls
   so far. The variant bounds rounds, while the budget bounds calls. -/
namespace Source.Client
open Comparison Scalar

theorem Ensures.with_trace {a : Version} {output : Kind} {c : Client} {p : Property}
    (proof : Ensures a output c p) :
    Ensures a output c (fun events x => Trace a c events x ∧ p events x) := by
  induction c generalizing p with
  | done y =>
    obtain ⟨valid, post⟩ := proof
    exact ⟨valid, ⟨rfl, rfl⟩, post⟩
  | ask q f ih =>
    obtain ⟨k, ready, rest⟩ := proof
    refine ⟨k, ready, fun x valid accepted => ?_⟩
    apply (ih x (rest x valid accepted)).weaken
    rintro vs y ⟨trace, post⟩
    exact ⟨⟨k, x, vs, rfl, ready, valid, accepted, trace⟩, post⟩

theorem Trace.bind {a : Version} {c : Client} {f : Datum → Client}
    {xs ys : History} {x y : Datum} (first : Trace a c xs x)
    (rest : Trace a (f x) ys y) : Trace a (Client.bind c f) (xs ++ ys) y := by
  induction c generalizing xs with
  | done =>
    obtain ⟨rfl, rfl⟩ := first
    exact rest
  | ask q next ih =>
    obtain ⟨k, z, tail, rfl, ready, valid, spec, steps⟩ := first
    exact ⟨k, z, tail ++ ys, rfl, ready, valid, spec, ih z steps⟩

structure Iteration (σ : Type) where
  active : σ → Bool
  body : σ → Client
  next : σ → Datum → σ
  finish : σ → Datum
  rank : σ → Nat

namespace Iteration
variable {σ : Type}

/- Client continuations must be defined even for ill-typed answers. The
   guard makes this tree well founded for every answer. The rule below
   proves the guard always passes on every contract-admitted path. -/
def client (m : Iteration σ) (s : σ) : Client :=
  if m.active s then
    (m.body s).bind fun x =>
      if _ : m.rank (m.next s x) < m.rank s then m.client (m.next s x)
      else .done (m.finish s)
  else .done (m.finish s)
termination_by m.rank s

-- Any finite prefix, described using only the test and the contracts.
-- This relation includes no rank guard, call budget or artificial limit.
inductive Steps (m : Iteration σ) (a : Version) : σ → History → Nat → σ → Prop where
  | nil {s : σ} : Steps m a s [] 0 s
  | more {s t : σ} {vs ws : History} {x : Datum} {rounds : Nat}
      (live : m.active s = true) (batch : Trace a (m.body s) vs x)
      (tail : Steps m a (m.next s x) ws rounds t) :
      Steps m a s (vs ++ ws) (rounds + 1) t

structure Rule (m : Iteration σ) (a : Version) (output : Kind)
    (inv : History → σ → Prop) (budget : σ → Nat) : Prop where
  stop : ∀ prior s, inv prior s → m.active s = false → Inputs [output] [m.finish s]
  more : ∀ prior s, inv prior s → m.active s = true →
    ∃ k, Ensures a k (m.body s) fun vs x =>
      inv (prior ++ vs) (m.next s x) ∧ m.rank (m.next s x) < m.rank s ∧
        vs.length + budget (m.next s x) ≤ budget s

variable {m : Iteration σ} {a b : Version} {output : Kind}
    {inv : History → σ → Prop} {budget : σ → Nat}
    {prior events : History} {s t : σ} {rounds : Nat} {y : Datum}

theorem Steps.snoc {batch : History} {x : Datum} (path : m.Steps a s events rounds t)
    (live : m.active t = true) (next : Trace a (m.body t) batch x) :
    m.Steps a s (events ++ batch) (rounds + 1) (m.next t x) := by
  induction path with
  | nil => simpa only [List.nil_append, List.append_nil] using Steps.more live next .nil
  | more first allowed _ ih =>
    rw [List.append_assoc]
    exact .more first allowed (ih live next)

theorem Steps.bounds (verified : Verified a) (rule : m.Rule a output inv budget)
    (initial : inv prior s) (path : m.Steps a s events rounds t) :
    inv (prior ++ events) t ∧ rounds + m.rank t ≤ m.rank s ∧
      events.length + budget t ≤ budget s := by
  induction path generalizing prior with
  | nil => simp [initial]
  | more live batch _ ih =>
    obtain ⟨_, step⟩ := rule.more _ _ initial live
    obtain ⟨_, kept, decrease, cost⟩ := step.all_traces verified batch
    obtain ⟨last, size, bound⟩ := ih kept
    exact ⟨by simpa only [List.append_assoc] using last, by omega,
      by rw [List.length_append]; omega⟩

-- An arbitrary sequence of replies admitted by the specifications reaches
-- a false test. This holds independently of the guard in client.
theorem Rule.terminates (verified : Verified a) (rule : m.Rule a output inv budget)
    (states : Nat → σ) (initial : inv prior (states 0))
    (allowed : ∀ i, m.active (states i) = true →
      ∃ vs x, Trace a (m.body (states i)) vs x ∧ m.next (states i) x = states (i+1)) :
    ∃ n, n ≤ m.rank (states 0) ∧ m.active (states n) = false := by
  apply Classical.byContradiction
  intro h
  have reach (n : Nat) (bound : n ≤ m.rank (states 0) + 1) :
      ∃ vs, m.Steps a (states 0) vs n (states n) := by
    induction n with
    | zero => exact ⟨[], .nil⟩
    | succ n ih =>
      have live : m.active (states n) = true := by
        cases active : m.active (states n) with
        | true => rfl
        | false => exact False.elim (h ⟨n, by omega, active⟩)
      obtain ⟨_, path⟩ := ih (by omega)
      obtain ⟨_, _, batch, eq⟩ := allowed n live
      rw [← eq]
      exact ⟨_, path.snoc live batch⟩
  obtain ⟨_, path⟩ := reach _ (Nat.le_refl _)
  have := (path.bounds verified rule initial).2.1
  omega

theorem Rule.ensures (rule : m.Rule a output inv budget) (initial : inv prior s) :
    Ensures a output (m.client s) fun vs x =>
      ∃ n u, m.Steps a s vs n u ∧ inv (prior ++ vs) u ∧ m.active u = false ∧
        x = m.finish u ∧ n ≤ m.rank s ∧ vs.length + budget u ≤ budget s := by
  induction s using (measure m.rank).wf.induction generalizing prior with
  | h s ih =>
    rw [client]
    cases active : m.active s with
    | false =>
      rw [ite_eq_right (by decide)]
      exact ⟨rule.stop _ _ initial active, 0, s, .nil, by simpa using initial, active, rfl,
        Nat.zero_le _, by simp⟩
    | true =>
      rw [ite_eq_left rfl]
      obtain ⟨k, step⟩ := rule.more _ _ initial active
      apply Ensures.bind (middle := k)
      apply step.with_trace.weaken
      rintro vs x ⟨trace, invariant, decrease, cost⟩
      rw [dite_eq_left decrease]
      apply (ih _ decrease invariant).weaken
      rintro ws _ ⟨n, u, path, last, done, rfl, size, bound⟩
      exact ⟨n + 1, u, .more active trace path, by simpa only [List.append_assoc] using last,
        done, rfl, by omega, by rw [List.length_append]; omega⟩

theorem Steps.trace (verified : Verified a) (rule : m.Rule a output inv budget)
    (initial : inv prior s) (path : m.Steps a s events rounds t) (done : m.active t = false) :
    Trace a (m.client s) events (m.finish t) := by
  induction path generalizing prior with
  | nil =>
    rw [client, ite_eq_right (by simp [done])]
    exact ⟨rfl, rfl⟩
  | more live batch _ ih =>
    obtain ⟨_, step⟩ := rule.more _ _ initial live
    obtain ⟨_, kept, decrease, _⟩ := step.all_traces verified batch
    rw [client, ite_eq_left live]
    apply batch.bind
    rw [dite_eq_left decrease]
    exact ih kept done

theorem Rule.trace_iff (verified : Verified a) (rule : m.Rule a output inv budget)
    (initial : inv prior s) :
    Trace a (m.client s) events y ↔
      ∃ n u, m.Steps a s events n u ∧ m.active u = false ∧ y = m.finish u := by
  constructor
  · intro trace
    obtain ⟨_, n, u, path, _, done, eq, _⟩ := (rule.ensures initial).all_traces verified trace
    exact ⟨n, u, path, done, eq⟩
  · rintro ⟨n, u, path, done, rfl⟩
    exact path.trace verified rule initial done

theorem Rule.total (verified : Verified a) (rule : m.Rule a output inv budget)
    (initial : inv prior s) :
    ∃ vs n u, run a (m.client s) = some (vs, m.finish u) ∧ Inputs [output] [m.finish u] ∧
      m.Steps a s vs n u ∧ inv (prior ++ vs) u ∧ m.active u = false ∧
      n ≤ m.rank s ∧ vs.length + budget u ≤ budget s := by
  obtain ⟨vs, _, ran, typed, n, u, steps, last, done, rfl, bounds⟩ :=
    (rule.ensures initial).sound verified
  exact ⟨vs, n, u, ran, typed, steps, last, done, bounds⟩

theorem Rule.refine (rule : m.Rule a output inv budget) (h : Refines b.text a.text)
    (old : declarationsOf a.text = some a.ds) (new : declarationsOf b.text = some b.ds) :
    m.Rule b output inv budget := by
  refine ⟨rule.stop, ?_⟩
  intro vs state current active
  obtain ⟨k, post⟩ := rule.more _ _ current active
  exact ⟨k, h.ensures old new post⟩

end Iteration
end Source.Client
