import Position
import NumericClosure

set_option exponentiation.threshold 4096

namespace JSNum
open Rounding

-- Integer magnitudes up through 2^53 are exactly representable. At the
-- endpoint the spacing doubles but 2^53 itself still lies on the grid.
theorem exact_integer (n : Nat) (h : n ≤ 2 ^ 53) :
    round (n * scale) 1 < infinity ∧ units (round (n * scale) 1) = n * scale := by
  apply exact_below_infinity
  · rcases Nat.eq_or_lt_of_le h with rfl | h
    · decide +kernel
    by_cases hz : n * scale = 0
    · rw [hz]; exact Nat.dvd_zero _
    have lt : n * scale < 2 ^ (53 + 1074) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right h scale_pos
    have log := (Nat.log2_lt hz).mpr lt
    have le : excess (n * scale) ≤ 1074 := by unfold excess; omega
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ le) (Nat.dvd_mul_left ..)
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right scale h) (by decide +kernel)

theorem signed_natAbs (z : Int) : signed (decide (z < 0)) z.natAbs = z := by
  unfold signed; split <;> simp_all <;> omega

theorem signed_mul (s : Bool) (m k : Nat) :
    signed s m * (k : Int) = signed s (m * k) := by
  cases s <;> simp [signed, Int.neg_mul]

end JSNum

namespace JSNumber
open Rounding
open JSNum (signed scale scale_pos unscale)

def fromBig (z : Int) : JSNumber :=
  .ord (signed (decide (z < 0)) (round (z.natAbs * scale) 1))

-- A numeric update and a decimal literal use the same binary64 encoding.
set_option maxRecDepth 32000 in
theorem fromBig_one : fromBig 1 = .ord 4607182418800017408 := by rfl'

def ExactInteger (x : JSNumber) (z : Int) : Prop :=
  ∃ r : Int, x.raw = .ord r ∧ r.natAbs < infinity ∧ unscale r = z * (scale : Int)

def asInt (x : JSNumber) : Int :=
  match x.raw with
  | .nan => 0
  | .ord r => signed (decide (r < 0)) (units r.natAbs / scale)

def isSafeInteger (x : JSNumber) : Bool :=
  x.isInteger && decide (x.asInt.natAbs < 2 ^ 53)

def toBig? (x : JSNumber) : Option Int :=
  if x.isInteger then some x.asInt else none

@[simp] theorem valid_fromBig (z : Int) : (fromBig z).Valid := by
  simp only [fromBig, Valid, raw_ord, JSNum.valid_ord, JSNum.signed_abs]
  exact round_le ..

theorem fromBig_spec (z : Int) (x : JSNumber) :
    fromBig z = x ↔ ∃ m : Nat, Nearest (z.natAbs * scale) 1 m ∧
      x = .ord (signed (decide (z < 0)) m) := by
  simp only [← round_iff (by decide : 0 < 1), fromBig]
  grind

theorem fromBig_exact (z : Int) (h : z.natAbs ≤ 2 ^ 53) : (fromBig z).ExactInteger z := by
  obtain ⟨small, exactUnits⟩ := JSNum.exact_integer _ h
  refine ⟨_, rfl, ?_, ?_⟩
  · rwa [JSNum.signed_abs]
  · rw [JSNum.unscale_signed, exactUnits, ← JSNum.signed_mul, JSNum.signed_natAbs]

theorem exact_unique {x : JSNumber} {a b : Int}
    (ha : x.ExactInteger a) (hb : x.ExactInteger b) : a = b := by
  obtain ⟨r, hr, _, hea⟩ := ha
  obtain ⟨s, hs, _, heb⟩ := hb
  have eq : r = s := JSNum.ord.inj (hr.symm.trans hs)
  subst s
  exact Int.eq_of_mul_eq_mul_right (by exact_mod_cast (Nat.ne_of_gt scale_pos)) (hea.symm.trans heb)

theorem integer_exact (x : JSNumber) (h : x.isInteger = true) : x.ExactInteger x.asInt := by
  unfold isInteger at h
  unfold ExactInteger asInt
  cases hr : x.raw with
  | nan => simp_all
  | ord r =>
    simp only [hr, decide_eq_true_eq] at h
    refine ⟨r, rfl, h.1, ?_⟩
    rw [JSNum.signed_mul, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.2)]
    rfl

theorem exact_integer {x : JSNumber} {z : Int} (h : x.ExactInteger z) :
    x.isInteger = true := by
  obtain ⟨r, hr, lt, he⟩ := h
  have hu := congrArg Int.natAbs he
  rw [unscale, JSNum.signed_abs, Int.natAbs_mul, Int.natAbs_natCast] at hu
  simp [isInteger, hr, lt, hu]

theorem toBig_spec (x : JSNumber) (z : Int) :
    x.toBig? = some z ↔ x.ExactInteger z := by
  unfold toBig?
  constructor
  · split
    next h => rintro ⟨⟩; exact integer_exact x h
    next => simp
  · intro h
    have hx := exact_integer h
    simp [hx, exact_unique (integer_exact x hx) h]

theorem safe_spec (x : JSNumber) : x.isSafeInteger = true ↔
    ∃ z, x.ExactInteger z ∧ z.natAbs < 2 ^ 53 := by
  simp only [isSafeInteger, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_, integer_exact x h.1, h.2⟩
  · rintro ⟨z, he, lt⟩
    have hi := exact_integer he
    exact ⟨hi, (exact_unique (integer_exact x hi) he).symm ▸ lt⟩

end JSNumber

namespace JSNumber
open Rounding
open JSNum (signed scale scale_pos unscale rounded)

theorem rounded_fromBig (z : Int) : fromBig z = .ord (rounded (z * (scale : Int)) 1) := by
  have sign : z * (scale : Int) < 0 ↔ z < 0 := by
    have hp : (0 : Int) < scale := by exact_mod_cast scale_pos
    simpa only [Int.zero_mul] using (Int.mul_lt_mul_right hp (b := z) (c := 0))
  simp [rounded, sign, fromBig, Int.natAbs_mul]

-- Conversion to bigint erases the sign of zero. Going back preserves
-- strict number equality, but Object.is may distinguish the two zeros.
theorem fromBig_of_exact {x : JSNumber} {z : Int} (h : x.ExactInteger z) :
    (fromBig z).raw = x.raw := by
  obtain ⟨r, hr, lt, he⟩ := h
  rw [rounded_fromBig, raw_ord, hr, ← he, JSNum.rounded_unscale (Nat.le_of_lt lt)]

@[simp] theorem integer_fromBig (z : Int) (h : z.natAbs ≤ 2 ^ 53) :
    (fromBig z).isInteger = true := exact_integer (fromBig_exact z h)

@[simp] theorem asInt_fromBig (z : Int) (h : z.natAbs ≤ 2 ^ 53) :
    (fromBig z).asInt = z :=
  exact_unique (integer_exact _ (integer_fromBig z h)) (fromBig_exact z h)

@[simp] theorem fromBig_asInt (x : JSNumber) (h : x.isInteger = true) :
    (fromBig x.asInt).raw = x.raw :=
  fromBig_of_exact (integer_exact x h)

@[simp] theorem safe_fromBig (z : Int) (h : z.natAbs ≤ 2 ^ 53) :
    (fromBig z).isSafeInteger = decide (z.natAbs < 2 ^ 53) := by
  simp [isSafeInteger, integer_fromBig z h, asInt_fromBig z h]

theorem toBig_fromBig (z : Int) (h : z.natAbs ≤ 2 ^ 53) :
    (fromBig z).toBig? = some z := (toBig_spec ..).mpr (fromBig_exact _ h)

theorem fromBig_toBig {x : JSNumber} {z : Int} (h : x.toBig? = some z) :
    (fromBig z).eq x = true ∧ ((fromBig z).same x = !x.isNegZero) := by
  have he := (toBig_spec ..).mp h
  have hx := fromBig_of_exact he
  rw [eq, hx]
  obtain ⟨r, hr, _, _⟩ := he
  rw [hr]
  unfold fromBig at hx ⊢
  cases x <;> simp_all

theorem length_conversion (n : Nat) (h : n < 2 ^ 53) :
    (fromBig n).toBig? = some (Int.ofNat n) :=
  toBig_fromBig _ (Nat.le_of_lt h)

theorem next_integer_lost :
    (fromBig (2 ^ 53 + 1)).toBig? = some (2 ^ 53) := by decide +kernel

end JSNumber

namespace Outcome

@[simp] def toBig (x : JSNumber) : Outcome Int := ⟨x.asInt, x.isInteger, .conversion⟩

theorem run_toBig (x : JSNumber) : (toBig x).run = x.toBig? := rfl

theorem toBig_fails (x : JSNumber) :
    (toBig x).failure = some .conversion ↔ ¬ ∃ z, x.ExactInteger z := by
  simp only [← JSNumber.toBig_spec, ← run_toBig, ← failure_iff]
  cases h : x.isInteger <;> simp [failure, h]

end Outcome

namespace Term

def toBig (t : Term JSNumber) : Term Int :=
  ⟨t.eval.bind JSNumber.toBig?, Outcome.bind t.out Outcome.toBig, by
    simp only [Outcome.run_bind, preserves, Outcome.run_toBig]⟩

@[simp] theorem toBig_out (t : Term JSNumber) :
    (toBig t).out = Outcome.bind t.out Outcome.toBig := rfl

theorem toBig_success (t : Term JSNumber) (z : Int) :
    (toBig t).eval = some z ↔ ∃ x, t.eval = some x ∧ x.ExactInteger z := by
  simp [toBig, Option.bind_eq_some_iff, JSNumber.toBig_spec]

end Term

namespace JSNumber

-- Put the hypotheses in the form used by comparisons in a TS guard.
@[grind =] theorem fromBig_bounded (z : Int)
    (lo : -9007199254740992 ≤ z) (hi : z ≤ 9007199254740992) :
    (fromBig z).asInt = z := by
  apply asInt_fromBig; omega

@[grind =] theorem integer_bounded (z : Int)
    (lo : -9007199254740992 ≤ z) (hi : z ≤ 9007199254740992) :
    (fromBig z).isInteger = true := by
  apply integer_fromBig; omega

@[simp] theorem safe_bounds (x : JSNumber) :
    x.isSafeInteger = (x.isInteger && decide (-9007199254740992 < x.asInt) &&
      decide (x.asInt < 9007199254740992)) := by
  rw [Bool.eq_iff_iff]
  simp only [isSafeInteger, Bool.and_eq_true, decide_eq_true_eq]
  cases h : x.isInteger <;> simp <;> omega

end JSNumber
