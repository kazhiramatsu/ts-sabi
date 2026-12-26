import Text
import Conversion

/- ECMAScript 6.1.4 specifies at most 2^53 - 1 UTF-16 code units.
   Refuse an out-of-domain concatenation even when the next operation
   does not inspect its length. This is a model fault, independent of
   any smaller allocation limit imposed by a particular engine. -/
namespace JSText

abbrev limit : Nat := 9007199254740992
@[simp] def Valid (s : Units) : Prop := s.length < limit

instance (s : Units) : Decidable (Valid s) := inferInstanceAs (Decidable (s.length < limit))

-- A structural record counterexample needs a string strictly longer
-- than every singleton field type. Reserve that one additional unit
-- only for literal discriminants in the type syntax.
abbrev Literal := {s : Units // s.length + 1 < limit}

@[simp] theorem literal_valid (s : Literal) : s.val.length < limit :=
  Nat.lt_trans (Nat.lt_succ_self _) s.property

def literal? (s : Units) : Option Literal :=
  if h : s.length + 1 < limit then some ⟨s, h⟩ else none

theorem literal_value (s : Literal) : literal? s.val = some s := by
  simp only [literal?, dite_eq_left s.property]

theorem length_exact (s : Units) (h : Valid s) :
    (JSNumber.fromBig s.length).toBig? = some (Int.ofNat s.length) :=
  JSNumber.length_conversion s.length h

theorem joined (a b : Units) : Valid (a ++ b) ↔ a.length + b.length < limit := by
  simp

theorem fits (a b : Units) (h : Valid a) :
    Valid (a ++ b) ↔ b.length < limit - a.length := by
  rw [joined]
  unfold Valid at h
  omega

-- Use a list term and its length theorem rather than evaluating the list.
def full (unit : UInt16) : Units := List.replicate (limit - 1) unit

@[simp] theorem full_length (unit : UInt16) : (full unit).length = limit - 1 :=
  List.length_replicate

theorem full_valid (unit : UInt16) : Valid (full unit) := by
  rw [Valid, full_length]
  decide

theorem full_overflow (unit : UInt16) (s : Units) :
    ¬ Valid (full unit ++ s) ↔ s ≠ [] := by
  rw [joined, full_length]
  cases s <;> simp [limit] <;> omega

end JSText

namespace Outcome
open JSText

@[simp] def concatText (a b : Outcome Units) : Outcome Units :=
  bind a fun x => bind b fun y =>
    ⟨x ++ y, decide (x.length + y.length < limit), .textCapacity⟩

theorem concatText_run (a b : Outcome Units) :
    (concatText a b).run =
      (a.run.bind fun x => b.run.map fun y => x ++ y).filter (fun s => decide (Valid s)) := by
  rw [concatText, run_bind]
  cases a.run with
  | none => rfl
  | some x =>
    rw [Option.bind_some, run_bind]
    cases b.run <;> simp [run, Option.filter]

theorem concatText_failure (a b : Outcome Units) :
    (concatText a b).failure =
      if !a.ok then a.failure else if !b.ok then b.failure
      else if a.value.length + b.value.length < limit then none else some .textCapacity := by
  cases ha : a.ok <;> cases hb : b.ok <;> simp [failure, ha, hb]

end Outcome

namespace Term
open JSText

def concatText (a b : Term Units) : Term Units :=
  ⟨(a.eval.bind fun x => b.eval.map fun y => x ++ y).filter (fun s => decide (Valid s)),
    Outcome.concatText a.out b.out, by
      rw [Outcome.concatText_run, a.preserves, b.preserves]⟩

@[simp] theorem concatText_out (a b : Term Units) :
    (concatText a b).out = Outcome.concatText a.out b.out := rfl

theorem concatText_success (a b : Term Units) (s : Units) :
    (concatText a b).eval = some s ↔
      ∃ x y, a.eval = some x ∧ b.eval = some y ∧ s = x ++ y ∧ x.length + y.length < limit := by
  simp [concatText, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  grind

theorem concatText_valid (a b : Term Units) (s : Units) (h : (concatText a b).eval = some s) :
    Valid s := by
  obtain ⟨x, y, _, _, rfl, size⟩ := (concatText_success a b s).mp h
  exact (joined x y).mpr size

end Term

attribute [simp] JSText.limit
