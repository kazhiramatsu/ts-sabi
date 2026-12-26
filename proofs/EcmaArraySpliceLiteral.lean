import EcmaArraySpliceDense

/- Nonnegative uint32 Number literals in the source reader. Each
   replacement is bounded so the result fits a real array at every
   possible input length, even if fewer items are available to delete.
   The independent specification uses the two slice operations from
   §23.1.3.28 and an array literal with spreads. -/
namespace ECMA.Arrays.Sparse.Splice
open Primitive Dense

def args (a d : Nat) (items : List Int) : Arguments :=
  .replace (.fromBig a) (.fromBig d) (items.map Value.big)

def before (s : State) (stop : JSNumber) :=
  removed s (densePlan 0 (startIndex s.length stop) [])

def after (s : State) (start : JSNumber) :=
  let i := startIndex s.length start
  removed s (densePlan i (s.length - i) [])

variable {xs ys : List Int} {a d : Nat}

theorem take_clipped (xs : List Int) (n : Nat) :
    xs.take (min n xs.length) = xs.take n := by
  rw [← List.take_take, List.take_length]

theorem drop_clipped (xs : List Int) (n : Nat) :
    xs.drop (min n xs.length) = xs.drop n := by
  by_cases le : n ≤ xs.length
  · rw [Nat.min_eq_left le]
  · have large : xs.length ≤ n := by omega
    rw [Nat.min_eq_right large, List.drop_length, List.drop_eq_nil_of_le large]

theorem clipped_edit (xs ys : List Int) (a d : Nat) :
    let i := min a xs.length
    let n := min d (xs.length-i)
    edited xs i n ys = edited xs a d ys ∧ deleted xs i n = deleted xs a d := by
  dsimp only
  constructor
  · have sum : min a xs.length + min d (xs.length - min a xs.length) = min (a+d) xs.length := by omega
    rw [edited, edited, sum, take_clipped, drop_clipped]
  · rw [deleted, deleted, ← List.length_drop, take_clipped, drop_clipped]

theorem room_for_all (valid : xs.length < NativeArray.limit) (front : a + ys.length ≤ maxLength)
    (shrink : ys.length ≤ d) : (edited xs a d ys).length < NativeArray.limit := by
  rw [edited_length]
  unfold maxLength at front
  unfold NativeArray.limit at valid ⊢
  omega

theorem literal_result (valid : xs.length < NativeArray.limit) (start : a ≤ maxLength)
    (del : d ≤ maxLength) (room : (edited xs a d ys).length < NativeArray.limit) :
    splice (copy xs) (args a d ys) = ⟨copy (edited xs a d ys), .ok (copy (deleted xs a d))⟩ ∧
    toSpliced (copy xs) (args a d ys) = ⟨copy xs, .ok (copy (edited xs a d ys))⟩ := by
  let i := min a xs.length
  let n := min d (xs.length-i)
  have setup : plan (copy xs).length (args a d ys) = densePlan i n ys := by
    simp only [copy_length, args, plan, start_nat _ _ start, count_nat _ _ del]
    rfl
  obtain ⟨same,cut⟩ := clipped_edit xs ys a d
  rw [splice, toSpliced, setup, ← same, ← cut]
  rw [← same] at room
  exact dense_result valid (by unfold n i; omega) room

theorem first_slice (valid : xs.length < NativeArray.limit) (start : a ≤ maxLength) :
    before (copy xs) (.fromBig a) = copy (xs.take a) := by
  rw [before, copy_length, start_nat _ _ start,
      dense_removed valid (by omega), deleted, List.drop_zero, take_clipped]

theorem last_slice (valid : xs.length < NativeArray.limit) (start : a ≤ maxLength) :
    after (copy xs) (.fromBig a) = copy (xs.drop a) := by
  simp only [after, copy_length, start_nat _ _ start]
  rw [dense_removed valid (by omega), deleted, ← List.length_drop, List.take_length, drop_clipped]

end ECMA.Arrays.Sparse.Splice
