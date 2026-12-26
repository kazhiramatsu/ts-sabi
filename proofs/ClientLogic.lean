import Client

/- Reason about a client's end-to-end property using only the contracts
   of its callees. A weak contract allows multiple possible continuations.
   The proof covers all of them, including those never taken in practice. -/
namespace Source
open Comparison Scalar

theorem Request.Ready.result_kind {a : Version} {q : Request} {r s : Kind}
    (va : Verified a) (one : q.Ready a r) (two : q.Ready a s) : r = s := by
  cases one with
  | call left sig valid =>
    cases two with
    | call right sig' ok =>
      have same := named_unique va left right
      cases same
      rw [sig] at sig'
      cases sig'
      rfl
  | guard => cases two; rfl

namespace Client

abbrev Property := History → Datum → Prop

def Ensures (a : Version) (output : Kind) : Client → Property → Prop
  | .done y, goal => Inputs [output] [y] ∧ goal [] y
  | .ask q f, goal => ∃ k, q.Ready a k ∧
      ∀ x, Inputs [k] [x] → q.Specifies a x →
        Ensures a output (f x) (fun rest y => goal ((q, x) :: rest) y)

variable {a b : Version} {c : Client} {output middle : Kind} {goal : Property}
    {history : History} {y : Datum}

theorem Ensures.sound (va : Verified a) (proof : Ensures a output c goal) :
    ∃ events result, run a c = some (events, result) ∧ Inputs [output] [result] ∧
      goal events result := by
  induction c generalizing goal with
  | done =>
    obtain ⟨typed, post⟩ := proof
    exact ⟨_, _, rfl, typed, post⟩
  | ask q f ih =>
    obtain ⟨k, ready, rest⟩ := proof
    obtain ⟨x, answer, typed, spec⟩ := ready.total va
    obtain ⟨events, z, ran, valid, post⟩ := ih x (rest x typed spec)
    exact ⟨_, _, by simp only [run, answer, Option.bind_eq_bind, Option.bind_some, ran],
      valid, post⟩

theorem Ensures.all_traces (va : Verified a) (proof : Ensures a output c goal)
    (trace : Trace a c history y) : Inputs [output] [y] ∧ goal history y := by
  induction c generalizing history goal with
  | done =>
    obtain ⟨rfl, rfl⟩ := trace
    exact proof
  | ask q f ih =>
    obtain ⟨_, ready, rest⟩ := proof
    obtain ⟨_, x, tail, rfl, other, valid, accepted, steps⟩ := trace
    cases ready.result_kind va other
    exact ih x (goal := fun rest y => goal ((q, x) :: rest) y) (rest x valid accepted) steps

theorem Typed.ensures_iff (va : Verified a) (typed : Typed a output c) :
    Ensures a output c goal ↔ ∀ events result, Trace a c events result → goal events result := by
  refine ⟨fun proof _ _ steps => (proof.all_traces va steps).2, ?_⟩
  induction typed generalizing goal with
  | done valid => exact fun post => ⟨valid, post _ _ ⟨rfl, rfl⟩⟩
  | ask ready _ ih =>
    intro post
    refine ⟨_, ready, fun x valid accepted => ih x valid ?_⟩
    intro events y tail
    exact post _ _ ⟨_, _, _, rfl, ready, valid, accepted, tail⟩

theorem Typed.ensures_exact (unique : UniquelySpecified a.text)
    (read : declarationsOf a.text = some a.ds) (typed : Typed a output c) :
    Ensures a output c goal ↔
      ∃ events result, run a c = some (events, result) ∧ goal events result := by
  constructor
  · intro proof
    obtain ⟨events, result, ran, _, post⟩ := proof.sound ⟨unique.1, read⟩
    exact ⟨events, result, ran, post⟩
  · rintro ⟨events, result, ran, post⟩
    apply (typed.ensures_iff ⟨unique.1, read⟩).mpr
    intro vs z trace
    have same := Option.some.inj ((trace.executed unique read).symm.trans ran)
    cases same
    exact post

def bind : Client → (Datum → Client) → Client
  | .done v, next => next v
  | .ask q f, next => .ask q (fun x => bind (f x) next)

variable {next : Datum → Client}

theorem Typed.bind (first : Typed a middle c)
    (second : ∀ x, Inputs [middle] [x] → Typed a output (next x)) :
    Typed a output (Client.bind c next) := by
  induction first with
  | done valid => exact second _ valid
  | ask ready _ ih => exact .ask ready ih

theorem Ensures.bind (first : Ensures a middle c fun vs x =>
      Ensures a output (next x) (fun ws y => goal (vs ++ ws) y)) :
    Ensures a output (Client.bind c next) goal := by
  induction c generalizing goal with
  | done v =>
    obtain ⟨_, post⟩ := first
    exact post
  | ask q f ih =>
    obtain ⟨_, ready, proof⟩ := first
    exact ⟨_, ready, fun x valid spec => ih x (proof x valid spec)⟩

theorem run_bind (a : Version) (c : Client) (next : Datum → Client) :
    run a (bind c next) = (do
      let (vs, x) ← run a c
      let (ws, y) ← run a (next x)
      some (vs ++ ws, y)) := by
  induction c with
  | done v =>
    simp only [bind, run, Option.bind_eq_bind, Option.bind_some, List.nil_append]
    cases run a (next v) <;> rfl
  | ask q f ih =>
    rw [bind, run, run]
    cases h : q.answer a with
    | none => rfl
    | some x =>
      simp only [Option.bind_eq_bind, Option.bind_some, ih]
      cases run a (f x) with
      | none => rfl
      | some pair =>
        obtain ⟨vs, z⟩ := pair
        simp only [Option.bind_some]
        cases run a (next z) <;> rfl

end Client
end Source
