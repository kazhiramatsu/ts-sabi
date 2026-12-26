import Arithmetic

set_option exponentiation.threshold 4096
namespace JSNum
open Rounding

-- The operands are in units of 2^-1074, so the exact product in the
-- same units is a rational with denominator 2^1074.
def scale : Nat := 2 ^ 1074

theorem scale_pos : 0 < scale := Nat.two_pow_pos _

def mulRanks (a b : Int) : JSNum :=
  if a.natAbs = infinity ∨ b.natAbs = infinity then
    if a = 0 ∨ b = 0 then nan
    else ord (signed (decide (a < 0) != decide (b < 0)) infinity)
  else ord (rounded (unscale a * unscale b) scale)

def mul : JSNum → JSNum → JSNum
  | ord a, ord b => mulRanks a b
  | _, _ => nan

@[simp] theorem mul_nan (x : JSNum) : mul x nan = nan := by cases x <;> rfl
@[simp] theorem nan_mul (x : JSNum) : mul nan x = nan := by cases x <;> rfl

theorem mul_comm (x y : JSNum) : mul x y = mul y x := by
  cases x with
  | nan => simp
  | ord a =>
    cases y with
    | nan => rfl
    | ord b =>
      simp only [mul, mulRanks, Int.mul_comm (unscale b) (unscale a),
        or_comm]
      cases decide (a < 0) <;> cases decide (b < 0) <;> rfl

theorem signed_ne_zero (s : Bool) {m : Nat} (h : m ≠ 0) : signed s m ≠ 0 := by
  cases s <;> simp [signed, h]

theorem signed_negative (s : Bool) {m : Nat} (h : m ≠ 0) :
    decide (signed s m < 0) = s := by
  cases s <;> simp [signed] <;> omega

end JSNum

namespace Binary64
open Rounding JSNum

inductive Product (x y : Binary64) : JSNum → Prop
  | nanL (h : x.IsNaN) : Product x y .nan
  | nanR (h : y.IsNaN) : Product x y .nan
  | indeterminate (a : ¬ x.IsNaN) (b : ¬ y.IsNaN)
      (inf : x.Infinite ∨ y.Infinite) (zero : x.IsZero ∨ y.IsZero) : Product x y .nan
  | infinite (a : ¬ x.IsNaN) (b : ¬ y.IsNaN)
      (inf : x.Infinite ∨ y.Infinite) (hx : ¬ x.IsZero) (hy : ¬ y.IsZero) :
      Product x y (.ord (signed (x.sign != y.sign) infinity))
  | finite (h : x.Finite) (k : y.Finite) (m : Nat)
      (hn : Nearest (x.exactUnits * y.exactUnits).natAbs scale m) :
      Product x y (.ord (signed (decide (x.exactUnits * y.exactUnits < 0)) m))

private theorem ordered_number (x : Binary64) (h : ¬x.IsNaN) :
    x.number = .ord (signed x.sign x.magnitude) := by
  unfold number JSNum.decode
  rw [ite_eq_right (mt (nan_iff x).mp h)]
  rfl

private theorem mul_nonfinite (x y : Binary64) (a : ¬x.IsNaN) (b : ¬y.IsNaN)
    (inf : x.Infinite ∨ y.Infinite) :
    x.number.mul y.number =
      if x.magnitude = 0 ∨ y.magnitude = 0 then nan
      else ord (signed (x.sign != y.sign) infinity) := by
  rw [ordered_number x a, ordered_number y b]
  have hinf : x.magnitude = infinity ∨ y.magnitude = infinity := by
    rwa [infinity_iff, infinity_iff]
  simp only [mul, mulRanks, signed_abs, ite_eq_left hinf]
  split
  next hz =>
    rcases hz with h | h
    · have h' := congrArg Int.natAbs h
      simp at h'
      simp [h']
    · have h' := congrArg Int.natAbs h
      simp at h'
      simp [h']
  next hz =>
    have xne : x.magnitude ≠ 0 := by intro h; simp [h] at hz
    have yne : y.magnitude ≠ 0 := by intro h; simp [h] at hz
    simp [signed_negative x.sign xne, signed_negative y.sign yne, xne, yne]

private theorem mul_finite (x y : Binary64) (h : x.Finite) (k : y.Finite) :
    x.number.mul y.number = .ord (rounded (x.exactUnits * y.exactUnits) scale) := by
  have hx := Nat.ne_of_lt ((finite_iff x).mpr h)
  have hy := Nat.ne_of_lt ((finite_iff y).mpr k)
  rw [finite_number _ h, finite_number _ k]
  simp [mul, mulRanks, hx, hy, unscale_signed, magnitude_units, exactUnits]

theorem mul_spec (x y : Binary64) (r : JSNum) :
    x.number.mul y.number = r ↔ Product x y r := by
  constructor
  · rintro rfl
    by_cases a : x.IsNaN
    · rw [(decode_nan _).mpr a, nan_mul]; exact .nanL a
    by_cases b : y.IsNaN
    · rw [(decode_nan _).mpr b, mul_nan]; exact .nanR b
    by_cases inf : x.Infinite ∨ y.Infinite
    · rw [mul_nonfinite x y a b inf]
      split
      next hz =>
        rw [zero_iff, zero_iff] at hz
        exact .indeterminate a b inf hz
      next hz =>
        rw [zero_iff, zero_iff, not_or] at hz
        exact .infinite a b inf hz.1 hz.2
    · have hx : x.Finite := ((classify x).resolve_left a).resolve_left (fun h => inf (.inl h))
      have hy : y.Finite := ((classify y).resolve_left b).resolve_left (fun h => inf (.inr h))
      rw [mul_finite x y hx hy]
      exact .finite hx hy _ (nearest _ _ scale_pos)
  · intro hp
    cases hp with
    | nanL a => rw [(decode_nan _).mpr a, nan_mul]
    | nanR b => rw [(decode_nan _).mpr b, mul_nan]
    | indeterminate a b inf hz =>
      rw [mul_nonfinite _ _ a b inf]
      simp [zero_iff, hz]
    | infinite a b inf hx hy =>
      rw [mul_nonfinite _ _ a b inf]
      simp [zero_iff, hx, hy]
    | finite h k m hn =>
      rw [mul_finite _ _ h k, rounded, (round_iff scale_pos).mpr hn]

end Binary64

namespace JSNum
open Rounding

@[simp] theorem mul_zero (a : Int) :
    mul (ord a) (ord 0) = if a.natAbs = infinity then nan else ord 0 := by
  simp [mul, mulRanks, rounded_zero scale_pos, show (0 : Nat) ≠ infinity by decide]

@[simp] theorem zero_mul (a : Int) :
    mul (ord 0) (ord a) = if a.natAbs = infinity then nan else ord 0 := by
  rw [mul_comm, mul_zero]

theorem rounded_cancel (z : Int) (d : Nat) (hd : 0 < d) :
    rounded (z * d) d = rounded z 1 := by
  unfold rounded
  have h : z * (d : Int) < 0 ↔ z < 0 := by
    have hp : 0 < (d : Int) := by omega
    have hn : 0 ≤ z * (d : Int) ↔ 0 ≤ z := Int.mul_nonneg_iff_of_pos_right hp
    omega
  simp [Int.natAbs_mul, h, round_cancel _ _ hd]

theorem unit_rank : unscale 4607182418800017408 = (scale : Int) := by decide +kernel

@[simp] theorem mul_one (a : Int) (ha : a.natAbs ≤ infinity) :
    mul (ord a) (ord 4607182418800017408) = ord a := by
  simp only [mul, mulRanks]
  split
  next h =>
    have hinf : a = infinity ∨ a = -(infinity : Int) := by unfold infinity at *; omega
    rcases hinf with rfl | rfl <;> rfl
  next =>
    rw [unit_rank, rounded_cancel _ _ scale_pos, rounded_unscale ha]

@[simp] theorem one_mul (a : Int) (ha : a.natAbs ≤ infinity) :
    mul (ord 4607182418800017408) (ord a) = ord a := by
  rw [mul_comm, mul_one a ha]

@[simp] theorem square_nonneg (a : Int) :
    le (ord 0) (mul (ord a) (ord a)) = true := by
  simp only [mul, mulRanks, or_self]
  split
  next h =>
    have ha : a ≠ 0 := by unfold infinity at h; omega
    simp [ha, signed]
  next =>
    rw [le_ord, decide_eq_true_eq, rounded, signed, ite_eq_right]
    · omega
    · simp
      by_cases ha : 0 ≤ unscale a
      · exact Int.mul_nonneg ha ha
      · have hn : 0 ≤ -unscale a := by omega
        simpa [Int.neg_mul_neg] using Int.mul_nonneg hn hn

end JSNum
