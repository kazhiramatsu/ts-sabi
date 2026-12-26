import RegExpIndexRuntime

namespace ECMA.RegExp.Index
open JSText

/- The same instance is used for every call. The count is the number
   of further calls after the first one, so no successful run can leave an
   unchecked initial index in the result. There is no automatic increment
   for zero-width successes of test. -/
def Matcher.tests (r : Matcher) (xs : Units) : Nat → Cell → Reply
  | 0, cell => r.test xs cell
  | n + 1, cell =>
      let first := r.test xs cell
      match first.result with
      | .error _ => first
      | .ok _ => r.tests xs n first.cell

theorem Matcher.tests_bound (r : Matcher) (xs : Units) (n : Nat) (cell : Cell)
    (active : r.stateful = true) (allowed : cell.writable = true) :
    ∃ (index : Nat) (b : Bool), index ≤ xs.length ∧
      r.tests xs n cell = ⟨.ok b, ⟨.fromBig index,true⟩⟩ := by
  induction n generalizing cell with
  | zero => exact ⟨_, _, r.updated_bound xs cell, r.writable xs cell active allowed⟩
  | succ n ih =>
      rw [tests, r.writable xs cell active allowed]
      exact ih _ rfl

theorem Matcher.tests_empty (r : Matcher) (n : Nat) (cell : Cell)
    (active : r.stateful = true) (allowed : cell.writable = true) :
    (r.tests [] n cell).cell.lastIndex = .fromBig 0 := by
  obtain ⟨i,b,bound,out⟩ := r.tests_bound [] n cell active allowed
  have zero : i = 0 := Nat.eq_zero_of_le_zero bound
  simp only [out, zero, show ((0 : Nat) : Int) = 0 by rfl]

theorem Matcher.tests_locked (r : Matcher) (xs : Units) (n : Nat) (cell : Cell)
    (active : r.stateful = true) (frozen : cell.writable = false) :
    r.tests xs n cell = ⟨.error .typeError,cell⟩ := by
  cases n <;> rw [tests, r.locked xs cell active frozen] <;> rfl

theorem Matcher.tests_plain (r : Matcher) (xs : Units) (n : Nat) (cell : Cell)
    (plain : r.stateful = false) :
    r.tests xs n cell = ⟨.ok (r.hit xs cell).isSome,cell⟩ := by
  induction n with
  | zero => exact r.unchanged xs cell plain
  | succ n ih =>
      rw [tests, r.unchanged xs cell plain]
      exact ih

end ECMA.RegExp.Index
