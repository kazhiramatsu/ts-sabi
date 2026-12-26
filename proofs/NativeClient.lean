import ClientLogic
import NativeDomain

/- Even a loose postcondition may only feed a representable result to
   the next stage. This includes all branches allowed by the contracts. -/
namespace Source
open Scalar Comparison

def Request.Native : Request → Prop
  | .guard _ v => v.Native
  | .call _ xs => ∀ x ∈ xs, x.Native

theorem Request.Ready.native {a : Version} {q : Request} {k : Kind}
    (ready : q.Ready a k) : q.Native := by
  cases ready with
  | call _ _ valid => exact valid.native
  | guard _ _ valid _ => exact (Primitive.Value.native_iff _).mpr valid

namespace Client

def Native (events : History) (y : Datum) :=
  y.Native ∧ ∀ step ∈ events, step.1.Native ∧ step.2.Native

variable {a : Version} {c : Client} {output : Kind} {events : History} {y : Datum}

theorem Trace.requests (trace : Trace a c events y) :
    ∀ step ∈ events, step.1.Native ∧ step.2.Native := by
  induction c generalizing events with
  | done =>
    obtain ⟨rfl, _⟩ := trace
    simp
  | ask q f ih =>
    obtain ⟨k, x, rest, rfl, ready, valid, _, tail⟩ := trace
    exact List.forall_mem_cons.mpr ⟨⟨ready.native, valid.native x (by simp)⟩, ih x tail⟩

theorem Typed.native (va : Verified a) (typed : Typed a output c) : Ensures a output c Native := by
  apply (typed.ensures_iff va).mpr
  intro history result trace
  have safe : Ensures a output c (fun _ _ => True) :=
    (typed.ensures_iff va).mpr (fun _ _ _ => trivial)
  have domain := (safe.all_traces va trace).1
  exact ⟨domain.native result (by simp), trace.requests⟩

theorem Typed.native_run (va : Verified a) (typed : Typed a output c) :
    ∃ history result, run a c = some (history, result) ∧ Native history result := by
  obtain ⟨history, result, run, _, safe⟩ := (typed.native va).sound va
  exact ⟨history, result, run, safe⟩

end Client
end Source
