import Nullish

namespace JSNumber

@[simp] def truthy (x : JSNumber) : Bool :=
  !x.isNaN && !x.eq (.ord 0)

theorem falsy_iff (x : JSNumber) :
    x.truthy = false ↔ x = nan ∨ x = negZero ∨ x = ord 0 := by
  cases x <;> simp

end JSNumber

namespace Primitive

@[simp] def Value.truthy : Value → Bool
  | .str s => !s.isEmpty
  | .num n => n.truthy
  | .big z => z != 0
  | .bool b => b
  | .sym _ => true
  | .null | .undef => false

theorem falsy_iff (v : Value) : v.truthy = false ↔
    v = .null ∨ v = .undef ∨ v = .bool false ∨ v = .str [] ∨ v = .big 0 ∨
    v = .num .nan ∨ v = .num .negZero ∨ v = .num (.ord 0) := by
  cases v <;> simp [-JSNumber.truthy, JSNumber.falsy_iff]

theorem nullish_falsy (v : Value) (h : v.nullish = true) : v.truthy = false := by
  cases v <;> simp_all

theorem same_truth (v w : Value) (h : v.same w = true) : v.truthy = w.truthy := by
  cases v <;> cases w <;> simp_all
  rename_i a b
  cases a <;> cases b <;> simp_all

-- Tag information can rule out some branches. Other primitive tags
-- have both truthy and falsy inhabitants.
def canTest (a : Atom) (b : Bool) : Bool :=
  if b then a != .null && a != .undef else a != .sym

theorem truth_may (v : Value) : canTest v.tag v.truthy = true := by
  cases v <;> simp [canTest]
  rename_i b
  cases b <;> rfl

end Primitive

namespace Primitive

def truthSample (a : Atom) : Value :=
  match a with
  | .str => .str [1]
  | .big => .big 1
  | .num => .num (.ord 1)
  | .bool => .bool true
  | _ => representative a

theorem canTest_iff (a : Atom) (b : Bool) :
    canTest a b = true ↔ ∃ v : Value, v.Valid ∧ v.tag = a ∧ v.truthy = b := by
  constructor
  · intro h
    refine ⟨if b then truthSample a else representative a, ?_⟩
    cases a <;> cases b <;> simp_all [truthSample, representative, canTest, Rounding.infinity]
  · rintro ⟨v, _, rfl, rfl⟩
    exact truth_may v

end Primitive

open Primitive

namespace Outcome

-- For && evaluate the right side when the left operand is truthy. For
-- || evaluate it when the left is falsy. The result is a payload.
def logical (andOp : Bool) (left right : Outcome Value) : Outcome Value :=
  bind left fun v => branch (ret (v.truthy == andOp)) right (ret v)

theorem logical_run (andOp : Bool) (left right : Outcome Value) :
    (logical andOp left right).run =
      left.run.bind (fun v => if v.truthy = andOp then right.run else some v) := by
  unfold logical
  simp only [run_bind, run_branch, run_ret, Option.bind_some, beq_iff_eq]

theorem logical_fault (andOp : Bool) (left right : Outcome Value) :
    (logical andOp left right).failure =
      if !left.ok then left.failure
      else if left.value.truthy = andOp then right.failure else none := by
  rw [logical, failure_bind, failure_branch]
  cases left.ok <;> cases left.value.truthy <;> cases andOp <;> simp [failure]

theorem bool_logical (andOp : Bool) (x y : Outcome Bool) :
    (logical andOp (unary x Value.bool) (unary y Value.bool)).run =
    ((if andOp then andThen x y else orElse x y).run.map Value.bool) := by
  rw [logical_run, run_unary, run_unary]
  cases andOp <;> simp only [Bool.false_eq_true, ite_false, ite_true, run_and, run_or] <;>
    cases x.run with
    | none => rfl
    | some b => cases b <;> rfl

end Outcome

namespace Term

def truth (t : Term Value) : Term Bool := unary t Value.truthy

def logical (andOp : Bool) (left right : Term Value) : Term Value :=
  ⟨left.eval.bind (fun v => if v.truthy = andOp then right.eval else some v),
   Outcome.logical andOp left.out right.out, by
     rw [Outcome.logical_run, left.preserves, right.preserves]⟩

@[simp] theorem logical_out (andOp : Bool) (left right : Term Value) :
    (logical andOp left right).out = Outcome.logical andOp left.out right.out := rfl

theorem logical_eval (andOp : Bool) (left right : Term Value) (v : Value) :
    (logical andOp left right).eval = some v ↔
      (left.eval = some v ∧ v.truthy ≠ andOp) ∨
      (∃ l, left.eval = some l ∧ l.truthy = andOp ∧ right.eval = some v) := by
  simp only [logical, Option.bind_eq_some_iff]
  grind

theorem logical_tag (andOp : Bool) (left right : Term Value) (v : Value)
    (h : (logical andOp left right).eval = some v) :
    (left.eval = some v ∧ canTest v.tag (!andOp) = true) ∨
    (∃ l, left.eval = some l ∧ canTest l.tag andOp = true ∧ right.eval = some v) := by
  rcases (logical_eval ..).mp h with ⟨hl, ne⟩ | ⟨l, hl, rfl, hr⟩
  · have ht : v.truthy = !andOp := by cases andOp <;> cases hv : v.truthy <;> simp_all
    exact Or.inl ⟨hl, ht ▸ truth_may v⟩
  · exact Or.inr ⟨l, hl, truth_may l, hr⟩

end Term

attribute [simp] Outcome.logical Term.truth

namespace Primitive.Value
variable (p : Prop) [Decidable p]

@[simp] theorem ite_str (x y : List UInt16) :
    (if p then str x else str y) = str (if p then x else y) := by split <;> rfl

@[simp] theorem ite_big (x y : Int) :
    (if p then big x else big y) = big (if p then x else y) := by split <;> rfl

@[simp] theorem ite_num (x y : JSNumber) :
    (if p then num x else num y) = num (if p then x else y) := by split <;> rfl

@[simp] theorem ite_bool (x y : Bool) :
    (if p then bool x else bool y) = bool (if p then x else y) := by split <;> rfl

end Primitive.Value
