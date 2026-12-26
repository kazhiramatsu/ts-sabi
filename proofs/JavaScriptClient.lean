import JavaScript
import ClientIteration
import NativeClient

/- An internal client can call implementations and guards by their
   declared names. Name resolution uses the verified manifest. Each
   answer is computed from a body read from the emitted module. -/
namespace Source.JavaScript
open Comparison Scalar Coverage Primitive

def answer (v : Version) (js : List Nat) : Request → Option Datum
  | .call n args => do
    let some (.pair i _) := Request.resolve v n | none
    let .ok x ← invoke v.text js v.ds i args | none
    some x
  | .guard n value => do
    let some (.guard i) := Request.resolve v n | none
    let p ← guardAtId v.text js v.ds i
    (callGuard p value).run.map Datum.bool

def run (v : Version) (js : List Nat) : Client → Option (Client.History × Datum)
  | .done y => some ([], y)
  | .ask q f => do
    let x ← answer v js q
    let (tail, y) ← run v js (f x)
    some ((q, x) :: tail, y)

-- A successful execution records the actual reply at each step. Client.Trace
-- instead permits any reply satisfying the original contract.
inductive Executed (v : Version) (js : List Nat) : Client → Client.History → Datum → Prop
  | done (y : Datum) : Executed v js (.done y) [] y
  | ask {q : Request} {f : Datum → Client} {x y : Datum} {tail : Client.History}
      (reply : answer v js q = some x) (rest : Executed v js (f x) tail y) :
      Executed v js (.ask q f) ((q, x) :: tail) y

variable {ts js : List Nat} {ds : List Decl} {v : Version}
    {c : Client} {output : Kind} {events : Client.History} {y : Datum} {goal : Client.Property}

theorem executed_iff : Executed v js c events y ↔ run v js c = some (events, y) := by
  constructor
  · intro steps
    induction steps with
    | done => rfl
    | ask reply _ ih => simp only [run, reply, Option.bind_eq_bind, Option.bind_some, ih]
  · induction c generalizing events with
    | done =>
      intro h
      cases Option.some.inj h
      exact .done _
    | ask q f ih =>
      intro h
      rw [run] at h
      obtain ⟨x, reply, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨tail, z⟩, rest, eq⟩ := Option.bind_eq_some_iff.mp h
      cases eq
      exact .ask reply (ih x rest)

-- Resolution can fail for unknown names or a request of the wrong form.
-- Correspondence holds even for those clients and for failed computations.
theorem Agrees.answer_eq (a : Agrees ts js ds) (q : Request) :
    answer ⟨ts, ds⟩ js q = q.answer ⟨ts, ds⟩ := by
  cases q with
  | call n args =>
    simp only [answer, Request.answer, a.invoke_eq] <;> rfl
  | guard n x =>
    simp only [answer, Request.answer]
    cases found : Request.resolve ⟨ts, ds⟩ n with
    | none => rfl
    | some t =>
      cases t with
      | pair => rfl
      | guard i =>
        have mem : Task.guard i ∈ tasks ds := List.mem_of_find?_eq_some found
        simp only [a.guard_eq mem]

theorem Agrees.run_eq (a : Agrees ts js ds) (c : Client) :
    run ⟨ts, ds⟩ js c = Client.run ⟨ts, ds⟩ c := by
  induction c with
  | done => rfl
  | ask q f ih => simp only [run, Client.run, a.answer_eq, ih]

theorem Agrees.clients (a : Agrees ts js ds) (correct : Source.TypedProgram ts)
    (typed : Client.Typed ⟨ts, ds⟩ output c) :
    ∃ events result, run ⟨ts, ds⟩ js c = some (events, result) ∧ Inputs [output] [result] ∧
      Client.Trace ⟨ts, ds⟩ c events result ∧ Client.Native events result := by
  obtain ⟨vs, z, ran, valid, trace⟩ := typed.total ⟨correct, a.read⟩
  exact ⟨vs, z, (a.run_eq c).trans ran, valid, trace, valid.native z (by simp), trace.requests⟩

theorem Agrees.property (a : Agrees ts js ds) (correct : Source.TypedProgram ts)
    (proof : Client.Ensures ⟨ts, ds⟩ output c goal) :
    ∃ events result, run ⟨ts, ds⟩ js c = some (events, result) ∧ Inputs [output] [result] ∧
      goal events result := by
  simp only [a.run_eq]
  exact proof.sound ⟨correct, a.read⟩

theorem Agrees.exact (a : Agrees ts js ds) (unique : UniquelySpecified ts)
    (typed : Client.Typed ⟨ts, ds⟩ output c) :
    Client.Trace ⟨ts, ds⟩ c events y ↔ run ⟨ts, ds⟩ js c = some (events, y) := by
  rw [a.run_eq]
  exact typed.exact unique a.read

theorem Agrees.property_iff (a : Agrees ts js ds) (unique : UniquelySpecified ts)
    (typed : Client.Typed ⟨ts, ds⟩ output c) :
    Client.Ensures ⟨ts, ds⟩ output c goal ↔
      ∃ events result, run ⟨ts, ds⟩ js c = some (events, result) ∧ goal events result := by
  simp only [a.run_eq]
  exact typed.ensures_exact unique a.read

-- Internal equivalence preserves the entire adaptive history, even when
-- the postconditions do not uniquely determine replies.
theorem Agrees.equivalent {ts' js' : List Nat} {ds' : List Decl}
    (a : Agrees ts js ds) (b : Agrees ts' js' ds') (same : Equivalent ts ts')
    (typed : Client.Typed ⟨ts, ds⟩ output c) :
    run ⟨ts, ds⟩ js c = run ⟨ts', ds'⟩ js' c := by
  rw [a.run_eq, b.run_eq]
  exact (same.client (b := ⟨ts', ds'⟩) a.read b.read typed).2

-- A refinement may change actual replies. Its real execution still satisfies
-- the earlier proof and constitutes a trace permitted by the earlier interface.
theorem Agrees.refined (a : Agrees ts js ds) (h : Refines ts v.text)
    (old : declarationsOf v.text = some v.ds) (proof : Client.Ensures v output c goal) :
    ∃ vs x, run ⟨ts, ds⟩ js c = some (vs, x) ∧ Inputs [output] [x] ∧
      Client.Trace v c vs x ∧ goal vs x := by
  simp only [a.run_eq]
  exact h.sound (b := ⟨ts, ds⟩) old a.read proof.with_trace

theorem Agrees.refined_eq {ts' js' : List Nat} {ds' : List Decl}
    (a : Agrees ts js ds) (b : Agrees ts' js' ds') (h : Refines ts' ts)
    (unique : UniquelySpecified ts) (typed : Client.Typed ⟨ts, ds⟩ output c) :
    run ⟨ts, ds⟩ js c = run ⟨ts', ds'⟩ js' c := by
  rw [a.run_eq, b.run_eq]
  obtain ⟨va, vb, ext⟩ := h.extension (a := ⟨ts, ds⟩) (b := ⟨ts', ds'⟩) a.read b.read
  exact (typed.transfer va vb (ext.includes va vb unique)).2

-- A separate entry point models an external caller. Check each requested
-- name in the actual module before issuing the call. A private helper may
-- still be invoked inside an exported implementation.
def exposed (surface : Option (List Binding)) (q : Request) : Bool :=
  let name := match q with | .call n _ | .guard n _ => n
  surface.any fun bs => bs.any fun b => b.exported && b.name == name

def Public (ts : List Nat) (events : Client.History) : Prop :=
  ∀ step ∈ events, exposed (expectedBindings ts) step.1 = true

def runPublic (v : Version) (js : List Nat) : Client → Option (Client.History × Datum)
  | .done y => some ([], y)
  | .ask q f => do
    guard (exposed (bindings js) q)
    let x ← answer v js q
    let (tail, y) ← runPublic v js (f x)
    some ((q, x) :: tail, y)

theorem public_run_iff :
    runPublic v js c = some (events, y) ↔
      Executed v js c events y ∧ ∀ step ∈ events, exposed (bindings js) step.1 = true := by
  constructor
  · induction c generalizing events with
    | done =>
      intro h
      cases Option.some.inj h
      exact ⟨.done _, by simp⟩
    | ask q f ih =>
      intro h
      rw [runPublic] at h
      obtain ⟨_, available, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨x, reply, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨tail, z⟩, rest, eq⟩ := Option.bind_eq_some_iff.mp h
      cases eq
      obtain ⟨ran, allowed⟩ := ih x rest
      have openName : exposed (bindings js) q = true := by
        cases h : exposed (bindings js) q with
        | true => rfl
        | false => simp [guard, h] at available
      exact ⟨.ask reply ran, List.forall_mem_cons.mpr ⟨openName, allowed⟩⟩
  · rintro ⟨steps, allowed⟩
    induction steps with
    | done => rfl
    | ask reply _ ih =>
      obtain ⟨openName, tail⟩ := List.forall_mem_cons.mp allowed
      simp only [runPublic, openName, reply, Option.bind_eq_bind, Option.bind_some, ih tail] <;>
        rfl

theorem Agrees.public_iff (a : Agrees ts js ds) :
    runPublic ⟨ts, ds⟩ js c = some (events, y) ↔
      Client.run ⟨ts, ds⟩ c = some (events, y) ∧ Public ts events := by
  rw [public_run_iff, executed_iff, a.run_eq, a.surface]
  rfl

theorem Agrees.public_exact (a : Agrees ts js ds) (unique : UniquelySpecified ts)
    (typed : Client.Typed ⟨ts, ds⟩ output c) :
    runPublic ⟨ts, ds⟩ js c = some (events, y) ↔
      Client.Trace ⟨ts, ds⟩ c events y ∧ Public ts events := by
  rw [a.public_iff, typed.exact unique a.read]

theorem Agrees.public_property (a : Agrees ts js ds) (correct : Source.TypedProgram ts)
    (proof : Client.Ensures ⟨ts, ds⟩ output c fun vs x => Public ts vs ∧ goal vs x) :
    ∃ vs x, runPublic ⟨ts, ds⟩ js c = some (vs, x) ∧ Inputs [output] [x] ∧ goal vs x := by
  obtain ⟨vs, x, ran, valid, visible, claim⟩ := proof.sound ⟨correct, a.read⟩
  exact ⟨vs, x, a.public_iff.mpr ⟨ran, visible⟩, valid, claim⟩

-- Contract refinement alone need not preserve the exports of a module.
theorem Agrees.public_refined (a : Agrees ts js ds) (h : Refines ts v.text)
    (old : declarationsOf v.text = some v.ds)
    (kept : ∀ q, exposed (expectedBindings v.text) q → exposed (expectedBindings ts) q)
    (proof : Client.Ensures v output c fun vs x => Public v.text vs ∧ goal vs x) :
    ∃ vs x, runPublic ⟨ts, ds⟩ js c = some (vs, x) ∧ Inputs [output] [x] ∧
      Client.Trace v c vs x ∧ goal vs x := by
  obtain ⟨vs, x, ran, valid, trace, visible, claim⟩ := a.refined h old proof
  rw [a.run_eq] at ran
  exact ⟨vs, x, a.public_iff.mpr ⟨ran, fun step mem => kept _ (visible step mem)⟩,
    valid, trace, claim⟩

end Source.JavaScript
