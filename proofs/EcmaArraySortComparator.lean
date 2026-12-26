import EcmaArraySortOrder
import EcmaArrayIndexedExpr

/- A strict ternary comparator returns only -1, +0 or +1, all Numbers.
   Each projected key is a bigint. The parser chooses only closed
   arithmetic expressions in the item and an optional captured bigint.
   No position is supplied to the comparator, so its formula never uses
   the indexed fragment's position constructor. -/
namespace ECMA.Arrays.Sort
open Primitive

structure Key where
  formula : Indexed.Formula
  descending : Bool
  deriving DecidableEq

def Key.value (k : Key) (c x : Int) := k.formula.value c 0 x

def Key.rank (k : Key) (c : Int) : Rank :=
  fun x => if k.descending then -(k.value c x) else k.value c x

def Key.code (k : Key) (c x : Int) := k.formula.code c (.ord 0) (.big x)

def unitNumber (negative : Bool) : JSNumber :=
  .ord (if negative then -0x3ff0000000000000 else 0x3ff0000000000000)

def unitExpr (negative : Bool) : Expr :=
  if negative then .una .neg (.lit (.num (unitNumber false))) else .lit (.num (unitNumber false))

def Key.comparator (k : Key) (c x y : Int) : Expr :=
  .cond (.bin .lt (k.code c x) (k.code c y)) (unitExpr (!k.descending))
    (.cond (.bin .gt (k.code c x) (k.code c y)) (unitExpr k.descending) (.lit (.num (.ord 0))))

def sign (a b : Int) : JSNumber :=
  if a < b then unitNumber true else if b < a then unitNumber false else .ord 0

def Key.compare (k : Key) (c x y : Int) := Indexed.runCode (k.comparator c x y)

def Key.before (k : Key) (c x y : Int) :=
  match k.compare c x y with
  | some (.ok (.num n)) => n.le (.ord 0)
  | _ => false

private theorem zeroExact : (JSNumber.ord 0).toBig? = some (Int.ofNat 0) := by decide +kernel

private theorem unitRuns (n : Bool) :
    Indexed.runCode (unitExpr n) = some (.ok (.num (unitNumber n))) := by
  cases n <;> rfl

private theorem comparisons (k : Key) (c x y : Int) :
    Indexed.runCode (.bin .lt (k.code c x) (k.code c y)) =
      some (.ok (.bool (decide (k.value c x < k.value c y)))) ∧
    Indexed.runCode (.bin .gt (k.code c x) (k.code c y)) =
      some (.ok (.bool (decide (k.value c y < k.value c x)))) := by
  have left := k.formula.runtime c x zeroExact
  have right := k.formula.runtime c y zeroExact
  unfold Indexed.runCode Effect.evaluate at left right ⊢
  constructor <;> simp only [Key.code, Eval.expr, left, right] <;> rfl

private theorem branch {test yes no : Expr} {b : Bool}
    (eval : Indexed.runCode test = some (.ok (.bool b))) :
    Indexed.runCode (.cond test yes no) =
      if b then Indexed.runCode yes else Indexed.runCode no := by
  unfold Indexed.runCode Effect.evaluate at eval ⊢
  rw [Eval.expr, eval]
  cases b <;> rfl

theorem Key.returns (k : Key) (c x y : Int) :
    k.compare c x y = some (.ok (.num (sign (k.rank c x) (k.rank c y)))) := by
  obtain ⟨lt, gt⟩ := comparisons k c x y
  rw [compare, comparator, branch lt, branch gt, unitRuns, unitRuns]
  have zero : Indexed.runCode (.lit (.num (.ord 0))) = some (.ok (.num (.ord 0))) := rfl
  rw [zero]
  cases d : k.descending <;> simp only [rank, d, sign, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq] <;> split <;>
    (repeat' first | rfl | omega | split)

theorem Key.evaluates (k : Key) (c x y : Int) :
    Effect.Evaluates [] [] (fun _ => 0) (k.comparator c x y)
      (.ok (.num (sign (k.rank c x) (k.rank c y)))) :=
  Effect.evaluate_sound (k.returns c x y)

theorem sign_order (x y : Int) :
    (sign x y).le (.ord 0) = decide (x ≤ y) := by
  rw [sign]
  split
  next lt => rw [decide_eq_true (Int.le_of_lt lt)]; rfl
  next ge =>
    split
    next gt => rw [decide_eq_false (Int.not_le.mpr gt)]; rfl
    next le => rw [decide_eq_true (Int.le_of_not_gt le)]; rfl

theorem Key.order (k : Key) (c : Int) : k.before c = le (k.rank c) := by
  funext x y
  rw [before, k.returns]
  exact sign_order _ _

-- CompareArrayElements receives Number directly. Its NaN replacement
-- and error branches cannot be reached for these comparison functions.
theorem sign_spec (x y : Int) :
    (sign x y).Valid ∧ (sign x y).isNaN = false ∧
      ((sign x y).lt (.ord 0) = true ↔ x < y) ∧
      ((sign x y).eq (.ord 0) = true ↔ x = y) ∧
      ((JSNumber.ord 0).lt (sign x y) = true ↔ x > y) := by
  have neg : (unitNumber true).Valid := by decide +kernel
  have pos : (unitNumber false).Valid := by decide +kernel
  rw [sign]
  split
  next h => exact ⟨neg, rfl, iff_of_true rfl h, iff_of_false (by decide) (by omega),
    iff_of_false (by decide) (by omega)⟩
  next ge =>
    split
    next h => exact ⟨pos, rfl, iff_of_false (by decide) ge,
      iff_of_false (by decide) (by omega), iff_of_true rfl h⟩
    next le => exact ⟨by decide, rfl, iff_of_false (by decide) ge,
      iff_of_true rfl (by omega), iff_of_false (by decide) le⟩

theorem Key.consistent (k : Key) (c : Int) :
    (∀ x, sign (k.rank c x) (k.rank c x) = .ord 0) ∧
    (∀ x y, k.before c x y = true ∨ k.before c y x = true) ∧
    ∀ x y z, k.before c x y = true → k.before c y z = true → k.before c x z = true := by
  rw [k.order]
  exact ⟨fun _ => by simp [sign], fun x y => Bool.or_eq_true_iff.mp (total _ x y), trans _⟩

end ECMA.Arrays.Sort
