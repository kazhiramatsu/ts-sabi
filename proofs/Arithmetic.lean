import Binary64
import Rounding

namespace Binary64
open Rounding

-- The hidden leading bit is absent when the exponent field is zero.
def significand (x : Binary64) : Nat :=
  if x.exponent.val = 0 then x.fraction.val else radix + x.fraction.val

def magnitudeUnits (x : Binary64) : Nat :=
  x.significand * 2 ^ (x.exponent.val - 1)

theorem magnitude_units (x : Binary64) : units x.magnitude = x.magnitudeUnits := by
  have h : x.fraction.val < radix := x.fraction.isLt
  unfold magnitude magnitudeUnits significand
  split
  next hz =>
    rw [hz, Nat.mul_zero, Nat.zero_add]
    have hu := units_pack x.fraction.val 0 (by omega) (Or.inl rfl)
    simpa using hu
  next hn =>
    have hq : 4503599627370496 * x.exponent.val + x.fraction.val =
        radix + x.fraction.val + radix * (x.exponent.val - 1) := by
      unfold radix
      omega
    rw [hq, units_pack _ _ (by omega) (by omega)]

def Infinite (x : Binary64) : Prop := x.exponent.val = 2047 ∧ x.fraction.val = 0
def Finite (x : Binary64) : Prop := x.exponent.val < 2047

theorem infinity_iff (x : Binary64) : x.magnitude = infinity ↔ x.Infinite := by
  have he := x.exponent.isLt
  have hf := x.fraction.isLt
  unfold infinity magnitude Infinite
  omega

theorem finite_iff (x : Binary64) : x.magnitude < infinity ↔ x.Finite := by
  have he := x.exponent.isLt
  have hf := x.fraction.isLt
  unfold infinity magnitude Finite
  omega

end Binary64

namespace JSNum
open Rounding

def signed (negative : Bool) (m : Nat) : Int :=
  if negative then -(m : Int) else (m : Int)

def unscale (rank : Int) : Int :=
  signed (decide (rank < 0)) (units rank.natAbs)

def rounded (z : Int) (d : Nat) : Int :=
  signed (decide (z < 0)) (round z.natAbs d)

@[simp] theorem signed_abs (negative : Bool) (m : Nat) :
    (signed negative m).natAbs = m := by cases negative <;> simp [signed]

@[simp] theorem signed_zero (b : Bool) : signed b 0 = 0 := by cases b <;> rfl

theorem unscale_signed (s : Bool) (m : Nat) : unscale (signed s m) = signed s (units m) := by
  unfold unscale
  rw [signed_abs]
  cases s
  · simp [signed]; omega
  · by_cases h : m = 0
    · simp [h]
    · simp [signed, Nat.pos_of_ne_zero h]

def addRanks (a b : Int) : JSNum :=
  if a.natAbs = infinity then
    if a = -b then nan else ord a
  else if b.natAbs = infinity then ord b
  else ord (rounded (unscale a + unscale b) 1)

def add : JSNum → JSNum → JSNum
  | ord a, ord b => addRanks a b
  | _, _ => nan

def sub (a b : JSNum) := add a b.neg

@[simp] theorem add_nan (x : JSNum) : add x nan = nan := by cases x <;> rfl
@[simp] theorem nan_add (x : JSNum) : add nan x = nan := by cases x <;> rfl

theorem add_comm (x y : JSNum) : add x y = add y x := by
  cases x with
  | nan => simp
  | ord a =>
    cases y with
    | nan => rfl
    | ord b =>
      simp only [add, addRanks, Int.add_comm (unscale b) (unscale a)]
      repeat' split
      all_goals simp <;> omega

end JSNum

namespace Binary64
open Rounding JSNum

def exactUnits (x : Binary64) : Int := signed x.sign x.magnitudeUnits

theorem finite_number (x : Binary64) (h : x.Finite) :
    x.number = .ord (signed x.sign x.magnitude) := by
  have lt := (finite_iff x).mpr h
  unfold number JSNum.decode signed
  rw [ite_eq_right (Nat.not_lt_of_le (Nat.le_of_lt lt))]

theorem infinite_number (x : Binary64) (h : x.Infinite) :
    x.number = .ord (signed x.sign infinity) := by
  rw [number, (infinity_iff x).mpr h]
  unfold JSNum.decode signed
  rfl

theorem classify (x : Binary64) : x.IsNaN ∨ x.Infinite ∨ x.Finite := by
  have he := x.exponent.isLt
  unfold IsNaN Infinite Finite
  omega

-- A field-level specification. For a finite sum the last constructor
-- chooses the unique closest magnitude among all candidates.
inductive Sum (x y : Binary64) : JSNum → Prop
  | nanL (h : x.IsNaN) : Sum x y .nan
  | nanR (h : y.IsNaN) : Sum x y .nan
  | infL (h : x.Infinite) (k : y.Finite) : Sum x y x.number
  | infR (h : x.Finite) (k : y.Infinite) : Sum x y y.number
  | infinities (h : x.Infinite) (k : y.Infinite) :
      Sum x y (if x.sign == y.sign then x.number else .nan)
  | finite (h : x.Finite) (k : y.Finite) (m : Nat)
      (hn : Nearest (x.exactUnits + y.exactUnits).natAbs 1 m) :
      Sum x y (.ord (signed (decide (x.exactUnits + y.exactUnits < 0)) m))

private theorem add_infinite (x y : Binary64) (h : x.Infinite) (k : y.Finite) :
    x.number.add y.number = x.number := by
  have lt := (finite_iff y).mpr k
  have ne : signed x.sign infinity ≠ -signed y.sign y.magnitude := by
    intro eq
    have := congrArg Int.natAbs eq
    simp at this
    omega
  rw [infinite_number _ h, finite_number _ k]
  simp [add, addRanks, ne]

private theorem add_infinities (x y : Binary64) (h : x.Infinite) (k : y.Infinite) :
    x.number.add y.number = (if x.sign == y.sign then x.number else .nan) := by
  rw [infinite_number _ h, infinite_number _ k]
  cases x.sign <;> cases y.sign <;> rfl

private theorem add_finite (x y : Binary64) (h : x.Finite) (k : y.Finite) :
    x.number.add y.number = .ord (rounded (x.exactUnits + y.exactUnits) 1) := by
  have hx := Nat.ne_of_lt ((finite_iff x).mpr h)
  have hy := Nat.ne_of_lt ((finite_iff y).mpr k)
  rw [finite_number _ h, finite_number _ k]
  simp [add, addRanks, hx, hy, unscale_signed, magnitude_units, exactUnits]

theorem add_spec (x y : Binary64) (r : JSNum) :
    x.number.add y.number = r ↔ Sum x y r := by
  constructor
  · rintro rfl
    rcases classify x with hx | hx | hx
    · rw [(decode_nan _).mpr hx, nan_add]
      exact .nanL hx
    · rcases classify y with hy | hy | hy
      · rw [(decode_nan _).mpr hy, add_nan]; exact .nanR hy
      · rw [add_infinities x y hx hy]; exact .infinities hx hy
      · rw [add_infinite x y hx hy]; exact .infL hx hy
    · rcases classify y with hy | hy | hy
      · rw [(decode_nan _).mpr hy, add_nan]; exact .nanR hy
      · rw [add_comm, add_infinite y x hy hx]; exact .infR hx hy
      · rw [add_finite x y hx hy]
        exact .finite hx hy _ (nearest _ _ (by decide))
  · intro hs
    cases hs with
    | nanL h => rw [(decode_nan _).mpr h, nan_add]
    | nanR h => rw [(decode_nan _).mpr h, add_nan]
    | infL h k => exact add_infinite x y h k
    | infR h k => rw [add_comm, add_infinite y x k h]
    | infinities h k => exact add_infinities x y h k
    | finite h k m hn =>
      rw [add_finite _ _ h k, rounded, (round_iff (by decide)).mpr hn]

theorem sub_spec (x y : Binary64) (r : JSNum) :
    x.number.sub y.number = r ↔ Sum x {y with sign := !y.sign} r := by
  rw [sub, negate_spec, add_spec]

end Binary64

namespace JSNum
open Rounding

def Valid : JSNum → Prop
  | nan => True
  | ord r => r.natAbs ≤ infinity

-- Keep validity opaque on symbolic expressions so closure lemmas can
-- apply before a case split on their result.
@[simp] theorem valid_nan : nan.Valid := True.intro
@[simp] theorem valid_ord (r : Int) : (ord r).Valid ↔ r.natAbs ≤ infinity := Iff.rfl

@[simp] def isFinite : JSNum → Bool
  | nan => false
  | ord r => decide (r.natAbs < infinity)

@[simp] def isNaN : JSNum → Bool
  | nan => true
  | ord _ => false

theorem valid_bits (s : Bool) (m : Nat) : (decode s m).Valid := by
  unfold decode
  split
  · trivial
  · change (signed s m).natAbs ≤ infinity
    rw [signed_abs]
    unfold infinity
    omega

private theorem signed_mono (f : Nat → Nat)
    (mono : ∀ {a b}, a ≤ b → f a ≤ f b) {x y : Int} (h : x ≤ y) :
    signed (decide (x < 0)) (f x.natAbs) ≤ signed (decide (y < 0)) (f y.natAbs) := by
  by_cases hx : x < 0
  · by_cases hy : y < 0
    · have := mono (show y.natAbs ≤ x.natAbs by omega)
      simp [signed, hx, hy, this]
    · simp [signed, hx, hy]
  · have := mono (show x.natAbs ≤ y.natAbs by omega)
    simp [signed, hx, show ¬ y < 0 by omega, this]

theorem unscale_mono {x y : Int} (h : x ≤ y) : unscale x ≤ unscale y :=
  signed_mono _ units_mono h

theorem rounded_mono {x y : Int} {d : Nat} (hd : 0 < d) (h : x ≤ y) :
    rounded x d ≤ rounded y d :=
  signed_mono (fun n => round n d) (round_mono hd) h

@[simp] theorem unscale_zero : unscale 0 = 0 := by simp [unscale]
@[simp] theorem rounded_zero {d : Nat} (hd : 0 < d) : rounded 0 d = 0 := by
  simp [rounded, hd]

theorem rounded_unscale {r : Int} (h : r.natAbs ≤ infinity) :
    rounded (unscale r) 1 = r := by
  have hround := round_exact h (by decide : 0 < 1)
  rw [Nat.mul_one] at hround
  unfold rounded unscale
  rw [signed_abs, hround]
  by_cases hr : r < 0
  · have hu := units_strict (show 0 < r.natAbs by omega)
    rw [units_zero] at hu
    simp [signed, hr, hu]; omega
  · simp [signed, hr]; omega

-- Rust proposes a rank for each decimal literal. Require an exact check
-- of its value in the kernel before accepting it in the embedding.
def Represents (n code : Nat) : Prop :=
  code < infinity ∧ units code = n * 2 ^ 1074

@[simp] def literal (n code : Nat) (_ : Represents n code) : JSNum := ord code

theorem literal_unique {n a b : Nat} (ha : Represents n a) (hb : Represents n b) :
    a = b := units_injective (ha.2.trans hb.2.symm)

theorem literal_valid (n code : Nat) (h : Represents n code) : (literal n code h).Valid :=
  Nat.le_of_lt h.1

@[simp] theorem add_zero (a : Int) (ha : a.natAbs ≤ infinity) :
    add (ord a) (ord 0) = ord a := by
  simp only [add, addRanks, unscale_zero, Int.add_zero, rounded_unscale ha]
  split <;> split <;> try rfl
  all_goals unfold infinity at *; omega

theorem finite_add_bounds (a b : Int) (ha : a.natAbs < infinity) (hb : b.natAbs < infinity) :
    (0 ≤ b → le (ord a) (add (ord a) (ord b)) = true) ∧
    (b ≤ 0 → le (add (ord a) (ord b)) (ord a) = true) := by
  simp [add, addRanks, Nat.ne_of_lt ha, Nat.ne_of_lt hb]
  have hr := rounded_unscale (Nat.le_of_lt ha)
  constructor
  · intro h
    have hs := unscale_mono h
    rw [unscale_zero] at hs
    have hm := rounded_mono (by decide : 0 < 1) (show unscale a ≤ unscale a + unscale b by omega)
    rwa [hr] at hm
  · intro h
    have hs := unscale_mono h
    rw [unscale_zero] at hs
    have hm := rounded_mono (by decide : 0 < 1) (show unscale a + unscale b ≤ unscale a by omega)
    rwa [hr] at hm

grind_pattern finite_add_bounds => add (ord a) (ord b)

end JSNum

namespace JSNum
open Rounding

@[simp] theorem unscale_neg (r : Int) : unscale (-r) = -unscale r := by
  by_cases h : r = 0
  · simp [h]
  simp only [unscale, signed, Int.natAbs_neg, decide_eq_true_eq]
  split <;> split <;> omega

@[simp] theorem sub_self (x : JSNum) (hx : x.Valid) :
    sub x x = if x.isFinite then ord 0 else nan := by
  cases x with
  | nan => rfl
  | ord r =>
    change r.natAbs ≤ infinity at hx
    rcases Nat.lt_or_eq_of_le hx with lt | eq
    · simp [sub, add, addRanks, Nat.ne_of_lt lt, lt, show unscale r + -unscale r = 0 by omega, rounded_zero (by decide : 0 < 1)]
    · simp [sub, add, addRanks, eq]

@[simp] theorem sub_nan : sub nan nan = nan := rfl

@[simp] theorem sub_self_rank (a : Int) :
    sub (ord a) (ord a) = if a.natAbs = infinity then nan else ord 0 := by
  simp (config := {contextual := true}) [sub, add, addRanks, show unscale a + -unscale a = 0 by omega,
    rounded_zero (by decide : 0 < 1)]

@[simp] theorem same_or_nan (x : JSNum) : (x.eq x || x.isNaN) = true := by
  cases x <;> simp

@[simp] theorem zero_add (a : Int) (ha : a.natAbs ≤ infinity) :
    add (ord 0) (ord a) = ord a := by rw [add_comm, add_zero a ha]

theorem finite_bits (x : Binary64) : x.number.isFinite = true ↔ x.Finite := by
  rcases x.classify with h | h | h
  · rw [(x.decode_nan).mpr h]
    have hn := (x.nan_iff).mpr h
    rw [← x.finite_iff]
    simp [infinity]; omega
  · rw [x.infinite_number h, ← x.finite_iff, (x.infinity_iff).mpr h]
    simp
  · rw [x.finite_number h]
    simp [h, (x.finite_iff).mpr h]

end JSNum
