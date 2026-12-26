import Conversion
set_option exponentiation.threshold 4096

/- Integral rounding takes a *finite* binary64 value in units of 2^-1074
   to an integer. Math.round resolves a half towards positive infinity.
   The zero sign must be handled before returning a number to the caller. -/
namespace Integral

inductive Mode where
  | trunc
  | floor
  | ceil
  | nearest
  deriving DecidableEq

def bump (m : Mode) (neg : Bool) (r s : Nat) : Bool :=
  match m with
  | .trunc => false
  | .floor => neg && r != 0
  | .ceil => !neg && r != 0
  | .nearest => if neg then decide (s < 2 * r) else decide (s ≤ 2 * r)

def magnitude (m : Mode) (neg : Bool) (n s : Nat) : Nat :=
  n / s + if bump m neg (n % s) s then 1 else 0

-- Half-open intervals characterize rounding independently of the
-- algorithm above. Both arguments are expressed in the same units.
def Within (m : Mode) (n value : Int) (s : Nat) : Prop :=
  match m with
  | .trunc => if n < 0 then value - s < n ∧ n ≤ value else value ≤ n ∧ n < value + s
  | .floor => value ≤ n ∧ n < value + s
  | .ceil => value - s < n ∧ n ≤ value
  | .nearest => 2 * value - s ≤ 2 * n ∧ 2 * n < 2 * value + s

open JSNum (signed)

theorem within (m : Mode) (neg : Bool) (n s : Nat) (hs : 0 < s) :
    Within m (signed neg n) (signed neg (magnitude m neg n s * s)) s := by
  have h : n / s * s + n % s = n := by rw [Nat.mul_comm, Nat.div_add_mod]
  have lt := Nat.mod_lt n hs
  unfold magnitude
  generalize n / s = q at *
  generalize n % s = r at *
  simp only [Nat.add_mul]
  generalize q * s = k at *
  cases m <;> cases neg <;>
    simp [Within, signed, bump] <;>
    (first | omega | split <;> (try simp_all) <;> omega)

theorem unique (m : Mode) (n a b : Int) (s : Nat)
    (ha : Within m n (a * s) s) (hb : Within m n (b * s) s) : a = b := by
  have le : ∀ x y : Int, x < y → x * s + s ≤ y * s := by
    intro x y lt
    have mul := Int.mul_le_mul_of_nonneg_right (show x + 1 ≤ y by omega)
      (Int.natCast_nonneg s)
    rwa [Int.add_mul, Int.one_mul] at mul
  rcases Int.lt_trichotomy a b with lt | eq | gt
  · have := le a b lt
    by_cases hn : n < 0 <;> cases m <;> simp [Within, hn] at ha hb <;> omega
  · exact eq
  · have := le b a gt
    by_cases hn : n < 0 <;> cases m <;> simp [Within, hn] at ha hb <;> omega

end Integral

namespace Integral
open JSNum (scale scale_pos signed unscale)
open Rounding

def target (m : Mode) (r : Int) : Int :=
  let neg := decide (r < 0)
  signed neg (magnitude m neg (units r.natAbs) scale)

theorem target_iff (m : Mode) (r z : Int) :
    target m r = z ↔ Within m (unscale r) (z * scale) scale := by
  have hw : Within m (unscale r) (target m r * scale) scale := by
    unfold target unscale
    rw [JSNum.signed_mul]
    exact within _ _ _ _ scale_pos
  exact ⟨fun h => h ▸ hw, fun h => unique m _ _ _ _ hw h⟩

theorem target_of_exact (m : Mode) {r z : Int} (h : unscale r = z * scale) :
    target m r = z := by
  rw [target_iff, h]
  have hp : (0 : Int) < scale := by exact_mod_cast scale_pos
  cases m <;> simp only [Within] <;> (first | omega | split <;> omega)

-- A nonintegral magnitude can only occur below 2^52. Its rounded
-- magnitude needs at most 53 bits, including a possible carry.
theorem fractional_lt (k : Nat) (h : units k % scale ≠ 0) :
    units k / scale < 2 ^ 52 := by
  have hk : shift k < 1074 := by
    apply Nat.lt_of_not_ge
    intro hn
    exact h (Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (Nat.pow_dvd_pow _ hn) (Nat.dvd_mul_left ..)))
  rw [Nat.div_lt_iff_lt_mul scale_pos]
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show shift k ≤ 1073 by omega)
  have bound := Nat.mul_lt_mul_of_pos_right (payload_range k).2.1 (Nat.two_pow_pos (shift k))
  exact Nat.lt_of_lt_of_le bound (Nat.le_trans (Nat.mul_le_mul_left _ le) (by decide +kernel))

theorem target_small (m : Mode) (r : Int) (h : units r.natAbs % scale ≠ 0) :
    (target m r).natAbs ≤ 2 ^ 53 := by
  have := fractional_lt _ h
  simp only [target, JSNum.signed_abs, magnitude]
  split <;> omega

end Integral

namespace JSNumber
open Integral (Mode target)
open JSNum (scale unscale)
open Rounding

def toIntegral (m : Mode) (x : JSNumber) : JSNumber :=
  match x.raw with
  | .nan => x
  | .ord r =>
    if x.isInteger || !x.isFinite then x
    else withSign (fromBig (target m r)).raw x.negative

theorem finite_rank (x : JSNumber) (h : x.isFinite = true) :
    ∃ r : Int, x.raw = .ord r ∧ r.natAbs < infinity := by
  unfold isFinite at h
  cases hr : x.raw <;> simp_all

@[simp] theorem integral_nonfinite (m : Mode) (x : JSNumber) (h : x.isFinite = false) :
    toIntegral m x = x := by
  unfold toIntegral; cases x.raw <;> simp [-isFinite, h]

@[simp] theorem integral_fixed (m : Mode) (x : JSNumber) (h : x.isInteger = true) :
    toIntegral m x = x := by
  unfold toIntegral; cases x.raw <;> simp [-isFinite, h]

theorem integral_exact (m : Mode) {x : JSNumber} {r : Int}
    (hr : x.raw = .ord r) (lt : r.natAbs < infinity) :
    (toIntegral m x).ExactInteger (target m r) := by
  by_cases hi : x.isInteger = true
  · rw [integral_fixed m x hi]
    have he := integer_exact x hi
    obtain ⟨s, hs, _, heq⟩ := he
    have eq := JSNum.ord.inj (hr.symm.trans hs)
    subst s
    rw [Integral.target_of_exact m heq]
    exact integer_exact x hi
  have rem : units r.natAbs % scale ≠ 0 := by
    simpa [isInteger, hr, lt] using hi
  have hf : x.isFinite = true := by simp [isFinite, hr, lt]
  have h := fromBig_exact _ (Integral.target_small m r rem)
  simpa [ExactInteger, toIntegral, hr, hi, hf, -isFinite] using h

theorem integral_iff (m : Mode) {x : JSNumber} {r : Int}
    (hr : x.raw = .ord r) (lt : r.natAbs < infinity) (z : Int) :
    (toIntegral m x).toBig? = some z ↔
    Integral.Within m (unscale r) (z * scale) scale := by
  rw [toBig_spec, ← Integral.target_iff]
  have he := integral_exact m hr lt
  exact ⟨fun h => exact_unique he h, fun eq => eq ▸ he⟩

theorem integer_finite {x : JSNumber} (h : x.isInteger = true) : x.isFinite = true := by
  obtain ⟨r, hr, lt, _⟩ := integer_exact x h
  simp [isFinite, hr, lt]

@[simp] theorem integral_integer (m : Mode) (x : JSNumber) :
    (toIntegral m x).isInteger = x.isFinite := by
  cases hf : x.isFinite with
  | true =>
    obtain ⟨r, hr, lt⟩ := finite_rank x hf
    exact exact_integer (integral_exact m hr lt)
  | false =>
    rw [integral_nonfinite m x hf]
    cases hi : x.isInteger
    · rfl
    · exact (integer_finite hi).symm.trans hf

@[simp] theorem integral_finite (m : Mode) (x : JSNumber) :
    (toIntegral m x).isFinite = x.isFinite := by
  cases hf : x.isFinite
  · rw [integral_nonfinite m x hf, hf]
  · exact integer_finite ((integral_integer m x).trans hf)

@[simp] theorem integral_twice (m k : Mode) (x : JSNumber) :
    toIntegral m (toIntegral k x) = toIntegral k x := by
  cases hf : x.isFinite
  · exact integral_nonfinite _ _ ((integral_finite k x).trans hf)
  · exact integral_fixed _ _ ((integral_integer k x).trans hf)

theorem integral_zero (m : Mode) (x : JSNumber) :
    (toIntegral m x).isNegZero =
      ((toIntegral m x).eq (.ord 0) && x.negative) := by
  have zero : x.isNegZero = (x.eq (.ord 0) && x.negative) := by
    cases x <;> simp <;> omega
  unfold toIntegral
  cases x.raw
  · exact zero
  · simp only
    split
    · exact zero
    · rw [isNegZero_withSign, eq, raw_withSign, raw_ord]

end JSNumber

namespace JSNum

theorem unscale_le_iff {a b : Int} (ha : a.natAbs ≤ Rounding.infinity)
    (hb : b.natAbs ≤ Rounding.infinity) : unscale a ≤ unscale b ↔ a ≤ b := by
  refine ⟨fun h => ?_, unscale_mono⟩
  have roundedLe := rounded_mono (by decide : 0 < 1) h
  rwa [rounded_unscale ha, rounded_unscale hb] at roundedLe

end JSNum

namespace JSNumber
open Integral (Mode target)

theorem integral_units (m : Mode) {x : JSNumber} {r : Int}
    (hr : x.raw = .ord r) (lt : r.natAbs < Rounding.infinity) :
    ∃ s : Int, (toIntegral m x).raw = .ord s ∧ s.natAbs < Rounding.infinity ∧
      Integral.Within m (JSNum.unscale r) (JSNum.unscale s) JSNum.scale := by
  obtain ⟨s, hs, lts, eq⟩ := integral_exact m hr lt
  refine ⟨s, hs, lts, ?_⟩
  rw [eq]
  exact (Integral.target_iff ..).mp rfl

@[simp] theorem integral_valid (m : Mode) (x : JSNumber) :
    (toIntegral m x).Valid ↔ x.Valid := by
  cases hf : x.isFinite with
  | false => rw [integral_nonfinite _ _ hf]
  | true =>
    obtain ⟨r, hr, lt⟩ := finite_rank x hf
    obtain ⟨s, hs, ls, _⟩ := integral_units m hr lt
    simp [hr, hs, Nat.le_of_lt lt, Nat.le_of_lt ls]

@[simp] theorem integral_nan (m : Mode) (x : JSNumber) :
    (toIntegral m x).isNaN = x.isNaN := by
  cases hf : x.isFinite with
  | false => rw [integral_nonfinite _ _ hf]
  | true =>
    obtain ⟨r, hr, lt⟩ := finite_rank x hf
    obtain ⟨s, hs, _, _⟩ := integral_units m hr lt
    simp [hr, hs]

@[simp] theorem floor_le (x : JSNumber) :
    (toIntegral .floor x).le x = !x.isNaN := by
  cases hf : x.isFinite with
  | false => rw [integral_nonfinite _ _ hf]; cases x <;> simp
  | true =>
    obtain ⟨r, hr, lt⟩ := finite_rank x hf
    obtain ⟨s, hs, ls, hw⟩ := integral_units .floor hr lt
    have := (JSNum.unscale_le_iff (Nat.le_of_lt ls) (Nat.le_of_lt lt)).mp hw.1
    simp [hr, hs, this]

@[simp] theorem le_ceil (x : JSNumber) :
    x.le (toIntegral .ceil x) = !x.isNaN := by
  cases hf : x.isFinite with
  | false => rw [integral_nonfinite _ _ hf]; cases x <;> simp
  | true =>
    obtain ⟨r, hr, lt⟩ := finite_rank x hf
    obtain ⟨s, hs, ls, hw⟩ := integral_units .ceil hr lt
    have := (JSNum.unscale_le_iff (Nat.le_of_lt lt) (Nat.le_of_lt ls)).mp hw.2
    simp [hr, hs, this]

theorem half_cases :
    toIntegral .nearest (.ord (-0x3fe0000000000000)) = negZero ∧
    toIntegral .nearest (.ord 0x3fe0000000000000) = .ord 0x3ff0000000000000 ∧
    toIntegral .nearest (.ord 0x3fdfffffffffffff) = .ord 0 ∧
    toIntegral .nearest (.ord (-0x3fe0000000000001)) = .ord (-0x3ff0000000000000) := by
  decide +kernel

end JSNumber

namespace JSNumber

@[simp] theorem floor_le_rank (r : Int) :
    (toIntegral .floor (.ord r)).raw.le (.ord r) = true := floor_le (.ord r)

@[simp] theorem le_ceil_rank (r : Int) :
    (JSNum.ord r).le (toIntegral .ceil (.ord r)).raw = true := le_ceil (.ord r)

@[simp] theorem integral_self_eq (m : Integral.Mode) (x : JSNumber) :
    (toIntegral m x).raw.eq (toIntegral m x).raw = !x.isNaN := by
  rw [← integral_nan m x, isNaN]
  cases (toIntegral m x).raw <;> simp

end JSNumber
