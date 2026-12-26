import Product

/- A signed zero is observable through division and Object.is. Keep that
   extra bit separately from the total order used for comparisons. -/
inductive JSNumber where
  | nan
  | negZero
  | ord (rank : Int)
  deriving Inhabited, DecidableEq

namespace JSNumber
open Rounding

def raw : JSNumber → JSNum
  | nan => .nan
  | negZero => .ord 0
  | ord n => .ord n

@[simp, grind =] theorem raw_ord (n : Int) : (ord n).raw = .ord n := rfl
@[simp] theorem raw_nan : nan.raw = .nan := rfl
@[simp] theorem raw_negZero : negZero.raw = .ord 0 := rfl
@[simp] theorem raw_ite (p : Prop) [Decidable p] (x y : JSNumber) :
    (if p then x else y).raw = if p then x.raw else y.raw := by
  split <;> rfl

@[simp] def negative : JSNumber → Bool
  | nan => false
  | negZero => true
  | ord n => decide (n < 0)

@[simp] def isNegZero : JSNumber → Bool
  | negZero => true
  | _ => false

def withSign (v : JSNum) (s : Bool) : JSNumber :=
  match v with
  | .nan => nan
  | .ord n => if n = 0 ∧ s then negZero else ord n

@[simp] theorem raw_withSign (v : JSNum) (s : Bool) : (withSign v s).raw = v := by
  cases v with
  | nan => rfl
  | ord n => cases s <;> by_cases h : n = 0 <;> simp [withSign, h]

@[simp] theorem isNegZero_withSign (v : JSNum) (s : Bool) :
    (withSign v s).isNegZero = (v.eq (.ord 0) && s) := by
  cases v with
  | nan => rfl
  | ord n =>
    cases s <;> by_cases h : n = 0 <;> simp [withSign, h]

@[simp] def Valid (x : JSNumber) := x.raw.Valid
@[simp] def eq (x y : JSNumber) := x.raw.eq y.raw
@[simp] def lt (x y : JSNumber) := x.raw.lt y.raw
@[simp] def le (x y : JSNumber) := x.raw.le y.raw
@[simp] def isNaN (x : JSNumber) := x.raw.isNaN
@[simp] def isFinite (x : JSNumber) := x.raw.isFinite
def same (x y : JSNumber) := decide (x = y)

@[simp] def literal (n code : Nat) (_ : JSNum.Represents n code) : JSNumber := ord code

def neg (x : JSNumber) := withSign x.raw.neg (!x.negative)
def add (x y : JSNumber) := withSign (x.raw.add y.raw) (x.isNegZero && y.isNegZero)
def sub (x y : JSNumber) := add x y.neg
def mul (x y : JSNumber) := withSign (x.raw.mul y.raw) (x.negative != y.negative)

@[simp] theorem neg_raw (x : JSNumber) : x.neg.raw = x.raw.neg := raw_withSign _ _
@[simp] theorem add_raw (x y : JSNumber) : (x.add y).raw = x.raw.add y.raw := raw_withSign _ _
@[simp] theorem sub_raw (x y : JSNumber) : (x.sub y).raw = x.raw.sub y.raw := by
  rw [sub, add_raw, neg_raw, JSNum.sub]
@[simp] theorem mul_raw (x y : JSNumber) : (x.mul y).raw = x.raw.mul y.raw := raw_withSign _ _

theorem strict_zero : eq negZero (ord 0) = true := rfl
theorem same_zero : same negZero (ord 0) = false := rfl
theorem same_nan : same nan nan = true := rfl
@[simp] theorem neg_twice (x : JSNumber) : neg (neg x) = x := by
  cases x with
  | nan | negZero => rfl
  | ord n =>
    by_cases h : n = 0
    · subst n; rfl
    · simp [neg, withSign, h]

@[simp] theorem same_self (x : JSNumber) : same x x = true := by simp [same]
@[simp] theorem same_ite_left (p : Prop) [Decidable p] (x y z : JSNumber) :
    same (if p then x else y) z = if p then same x z else same y z := by
  split <;> rfl
@[simp] theorem same_ite_right (p : Prop) [Decidable p] (x y z : JSNumber) :
    same x (if p then y else z) = if p then same x y else same x z := by
  split <;> rfl
@[simp] theorem same_ord (a b : Int) : same (ord a) (ord b) = decide (a = b) := by
  simp [same]
@[simp] theorem same_negZero_ord (a : Int) : same negZero (ord a) = false := rfl
@[simp] theorem same_nan_ord (a : Int) : same nan (ord a) = false := rfl
@[simp] theorem same_negZero (x : JSNumber) : same x negZero = x.isNegZero := by
  cases x <;> rfl
@[simp] theorem neg_zero : neg (ord 0) = negZero := rfl
@[simp] theorem neg_negZero : neg negZero = ord 0 := rfl

end JSNumber

namespace Binary64
open Rounding JSNumber

def value (x : Binary64) := JSNumber.withSign x.number x.sign

@[simp] theorem value_raw (x : Binary64) : x.value.raw = x.number := raw_withSign _ _

theorem valid (x : Binary64) : x.value.Valid := by
  rw [Valid, value_raw]
  exact JSNum.valid_bits _ _

def pack (s : Bool) (m : Nat) (h : m ≤ infinity) : Binary64 :=
  ⟨s, ⟨m / radix, by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < radix)]
    unfold infinity at h
    unfold radix
    omega⟩, ⟨m % radix, Nat.mod_lt _ (by decide : 0 < radix)⟩⟩

@[simp] theorem pack_magnitude (s : Bool) (m : Nat) (h : m ≤ infinity) :
    (pack s m h).magnitude = m := Nat.div_add_mod _ _

theorem pack_value (s : Bool) (m : Nat) (h : m ≤ infinity) :
    (pack s m h).value = if m = 0 ∧ s then negZero else ord (JSNum.signed s m) := by
  rw [value, number, pack_magnitude, JSNum.decode, ite_eq_right (Nat.not_lt_of_le h)]
  cases s <;> simp [pack, withSign, JSNum.signed]

theorem represents_iff (v : JSNumber) : v.Valid ↔ ∃ x : Binary64, x.value = v := by
  constructor
  · intro h
    cases v with
    | nan => exact ⟨⟨false, ⟨2047, by decide⟩, ⟨1, by decide⟩⟩, rfl⟩
    | negZero => exact ⟨pack true 0 (by decide), rfl⟩
    | ord r =>
      change r.natAbs ≤ infinity at h
      refine ⟨pack (decide (r < 0)) r.natAbs h, ?_⟩
      rw [pack_value]
      by_cases hr : r < 0
      · have hn : r.natAbs ≠ 0 := by omega
        simp [hr, hn, JSNum.signed]; omega
      · simp [hr, JSNum.signed]; omega
  · rintro ⟨x, rfl⟩
    exact x.valid

theorem value_eq (x y : Binary64) : x.value.eq y.value = true ↔ x.Equal y := by
  rw [eq, value_raw, value_raw, equal_spec]

theorem value_neg (x : Binary64) :
    x.value.neg = ({x with sign := !x.sign} : Binary64).value := by
  rw [neg, value_raw, negate_spec]
  unfold value number JSNum.decode
  have h : ({x with sign := !x.sign} : Binary64).magnitude = x.magnitude := rfl
  rw [h]
  cases hx : x.sign <;> by_cases hn : x.magnitude > infinity <;>
    by_cases hz : x.magnitude = 0 <;> simp [hx, hn, hz, infinity, withSign] at *

end Binary64

namespace JSNumber

theorem ext (x y : JSNumber) :
    x = y ↔ x.raw = y.raw ∧ x.isNegZero = y.isNegZero := by
  cases x <;> cases y <;> simp

theorem same_iff (x y : JSNumber) :
    x.same y = true ↔ (x.isNaN = true ∧ y.isNaN = true) ∨
      x.eq y = true ∧ x.isNegZero = y.isNegZero := by
  cases x <;> cases y <;> simp [same]

@[simp] theorem neg_zero_add (x y : JSNumber) :
    (x.add y).isNegZero = (x.isNegZero && y.isNegZero) := by
  rw [add, isNegZero_withSign]
  cases x <;> cases y <;> simp <;> rfl

end JSNumber

namespace Binary64
open JSNumber

theorem negative_zero (x : Binary64) :
    x.value.isNegZero = true ↔ x.IsZero ∧ x.sign = true := by
  rw [value, isNegZero_withSign, Bool.and_eq_true]
  unfold number JSNum.decode
  split
  next h =>
    have hz : ¬x.IsZero := by rw [← zero_iff]; omega
    simp [hz]
  next =>
    cases x.sign <;> simp [← zero_iff]

theorem negative_of_not_nan (x : Binary64) (h : ¬x.IsNaN) :
    x.value.negative = x.sign := by
  unfold value number JSNum.decode
  rw [ite_eq_right (mt (nan_iff x).mp h)]
  cases x.sign <;> by_cases hz : x.magnitude = 0 <;> simp [withSign, hz] <;> omega

theorem value_add (x y : Binary64) (v : JSNumber) :
    x.value.add y.value = v ↔
      Sum x y v.raw ∧ (x.value.isNegZero && y.value.isNegZero) = v.isNegZero := by
  rw [JSNumber.ext, add_raw, value_raw, value_raw, add_spec, neg_zero_add]

theorem value_sub (x y : Binary64) (v : JSNumber) :
    x.value.sub y.value = v ↔ Sum x {y with sign := !y.sign} v.raw ∧
      (x.value.isNegZero && y.value.neg.isNegZero) = v.isNegZero := by
  rw [sub, value_neg, value_add]

theorem value_mul (x y : Binary64) (v : JSNumber) :
    x.value.mul y.value = v ↔ Product x y v.raw ∧
      (v.raw.eq (.ord 0) && (x.sign != y.sign)) = v.isNegZero := by
  rw [JSNumber.ext, mul_raw, value_raw, value_raw, ← mul_spec]
  apply and_congr_right
  intro h
  rw [mul, isNegZero_withSign, value_raw, value_raw, ← h]
  by_cases hx : x.IsNaN
  · simp [(decode_nan _).mpr hx]
  by_cases hy : y.IsNaN
  · simp [(decode_nan _).mpr hy]
  rw [negative_of_not_nan _ hx, negative_of_not_nan _ hy]

end Binary64
