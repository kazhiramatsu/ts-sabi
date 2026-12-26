import Signed

namespace JSNumber
open Rounding

-- Encode the rounded magnitude, retaining the exact sign even at zero.
def magnitudeValue (negative : Bool) (m : Nat) : JSNumber :=
  if negative && m == 0 then negZero else ord (JSNum.signed negative m)

def quotientOf (a b : Nat) (negative : Bool) : JSNumber :=
  if (a = 0 ∧ b = 0) ∨ (a = infinity ∧ b = infinity) then nan
  else if a = infinity ∨ b = 0 then magnitudeValue negative infinity
  else if b = infinity then magnitudeValue negative 0
  else magnitudeValue negative (round (units a * JSNum.scale) (units b))

def div (x y : JSNumber) : JSNumber :=
  match x.raw, y.raw with
  | .ord a, .ord b => quotientOf a.natAbs b.natAbs (x.negative != y.negative)
  | _, _ => nan

def rem (x y : JSNumber) : JSNumber :=
  match x.raw, y.raw with
  | .ord a, .ord b =>
    if a.natAbs = infinity ∨ b.natAbs = 0 then nan
    else if b.natAbs = infinity then x
    else magnitudeValue x.negative (round (units a.natAbs % units b.natAbs) 1)
  | _, _ => nan

end JSNumber

namespace Binary64
open Rounding JSNumber
open Classical in
noncomputable def Quotient (x y : Binary64) (v : JSNumber) : Prop :=
  let sign := x.sign != y.sign
  if x.IsNaN ∨ y.IsNaN then v = nan
  else if (x.IsZero ∧ y.IsZero) ∨ (x.Infinite ∧ y.Infinite) then v = nan
  else if x.Infinite ∨ y.IsZero then v = magnitudeValue sign infinity
  else if y.Infinite then v = magnitudeValue sign 0
  else ∃ m, Nearest (x.magnitudeUnits * JSNum.scale) y.magnitudeUnits m ∧
       v = magnitudeValue sign m

open Classical in
noncomputable def Remainder (x y : Binary64) (v : JSNumber) : Prop :=
  if x.IsNaN ∨ y.IsNaN ∨ x.Infinite ∨ y.IsZero then v = nan
  else if y.Infinite then v = x.value
  else ∃ m, units m = x.magnitudeUnits % y.magnitudeUnits ∧
       v = magnitudeValue x.sign m

private theorem rank (x : Binary64) (h : ¬x.IsNaN) :
    x.value.raw = .ord (JSNum.signed x.sign x.magnitude) := by
  rw [value_raw, number, JSNum.decode, ite_eq_right (mt (nan_iff x).mp h)]
  rfl

theorem units_pos {x : Binary64} (h : ¬x.IsZero) : 0 < x.magnitudeUnits := by
  have hp := units_strict (Nat.pos_of_ne_zero (mt (zero_iff x).mp h))
  rwa [units_zero, magnitude_units] at hp

theorem div_spec (x y : Binary64) (v : JSNumber) :
    x.value.div y.value = v ↔ Quotient x y v := by
  classical
  by_cases hx : x.IsNaN
  · simp [div, (decode_nan _).mpr hx, Quotient, hx, eq_comm]
  by_cases hy : y.IsNaN
  · rw [div, rank _ hx, value_raw, (decode_nan _).mpr hy]
    simp [Quotient, hy, eq_comm]
  rw [div, rank _ hx, rank _ hy, negative_of_not_nan _ hx, negative_of_not_nan _ hy]
  simp only [JSNum.signed_abs, quotientOf, zero_iff, infinity_iff, magnitude_units,
    Quotient, hx, hy, false_or, ite_false]
  split
  · exact eq_comm
  split
  · exact eq_comm
  next h =>
    split
    · exact eq_comm
    have hd := units_pos (show ¬y.IsZero from fun e => h (Or.inr e))
    constructor
    · intro he
      exact ⟨_, nearest _ _ hd, he.symm⟩
    · rintro ⟨m, hn, rfl⟩
      rw [(round_iff hd).mpr hn]

theorem rem_spec (x y : Binary64) (v : JSNumber) :
    x.value.rem y.value = v ↔ Remainder x y v := by
  classical
  by_cases hx : x.IsNaN
  · simp [rem, (decode_nan _).mpr hx, Remainder, hx, eq_comm]
  by_cases hy : y.IsNaN
  · rw [rem, rank _ hx, value_raw, (decode_nan _).mpr hy]
    simp [Remainder, hy, eq_comm]
  rw [rem, rank _ hx, rank _ hy, negative_of_not_nan _ hx]
  simp only [JSNum.signed_abs, zero_iff, infinity_iff, magnitude_units,
    Remainder, hx, hy, false_or]
  split
  · exact eq_comm
  next h =>
    split
    · exact eq_comm
    have hp : x.magnitude ≤ infinity := Nat.le_of_not_lt (mt (nan_iff x).mp hx)
    have hne : y.magnitude ≠ 0 := by
      intro e
      exact h (.inr ((zero_iff _).mp e))
    have he := remainder_exact x.magnitude y.magnitude hp hne
    rw [magnitude_units, magnitude_units] at he
    constructor
    · intro hv
      exact ⟨_, he, hv.symm⟩
    · rintro ⟨m, hm, rfl⟩
      rw [units_injective (he.trans hm.symm)]

end Binary64

namespace JSNumber
open Rounding

@[simp] theorem magnitude_zero (s : Bool) :
    magnitudeValue s 0 = if s then negZero else ord 0 := by cases s <;> rfl
@[simp] theorem raw_magnitude (s : Bool) (m : Nat) :
    (magnitudeValue s m).raw = .ord (JSNum.signed s m) := by
  by_cases h : m = 0
  · subst m; cases s <;> rfl
  · simp [magnitudeValue, h]

theorem quotient_self (m : Nat) :
    quotientOf m m false = if m = 0 ∨ m = infinity then nan else ord 4607182418800017408 := by
  by_cases hz : m = 0
  · subst m; rfl
  by_cases hi : m = infinity
  · subst m; rfl
  have hp : 0 < units m := by simpa using units_strict (Nat.pos_of_ne_zero hz)
  have he := round_exact (m := 4607182418800017408) (by decide) hp
  have hu : units 4607182418800017408 = JSNum.scale := by decide +kernel
  rw [hu, Nat.mul_comm] at he
  simp only [quotientOf, hz, hi, he, false_and, false_or, ite_false]
  rfl

@[simp] theorem div_nan (x : JSNumber) : x.div nan = nan := by cases x <;> rfl
@[simp] theorem nan_div (x : JSNumber) : div nan x = nan := by cases x <;> rfl
@[simp] theorem rem_nan (x : JSNumber) : x.rem nan = nan := by cases x <;> rfl
@[simp] theorem nan_rem (x : JSNumber) : rem nan x = nan := by cases x <;> rfl
@[simp] theorem div_negZero_self : div negZero negZero = nan := rfl
@[simp] theorem negZero_div_zero : div negZero (ord 0) = nan := rfl
@[simp] theorem rem_negZero_self : rem negZero negZero = nan := rfl

@[simp] theorem div_self (a : Int) :
    div (ord a) (ord a) =
      if a = 0 ∨ a.natAbs = infinity then nan else ord 4607182418800017408 := by
  simp [div, quotient_self]

@[simp] theorem rem_self (a : Int) :
    rem (ord a) (ord a) =
      if a = 0 ∨ a.natAbs = infinity then nan else
      if a < 0 then negZero else ord 0 := by
  by_cases hz : a = 0
  · subst a; rfl
  by_cases hi : a.natAbs = infinity <;>
    simp [rem, hz, hi, round_zero (by decide : 0 < 1)]

@[simp] theorem div_zero (a : Int) :
    div (ord a) (ord 0) =
      if a = 0 then nan else magnitudeValue (decide (a < 0)) infinity := by
  simp [div, quotientOf, show (0 : Nat) ≠ infinity by decide]

@[simp] theorem rem_zero (x : JSNumber) : rem x (ord 0) = nan := by
  cases x <;> simp [rem]

end JSNumber

@[simp, grind =] theorem JSNum.signed_true (m : Nat) : JSNum.signed true m = -(m : Int) := rfl
@[simp, grind =] theorem JSNum.signed_false (m : Nat) : JSNum.signed false m = (m : Int) := rfl
