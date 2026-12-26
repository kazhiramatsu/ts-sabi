import Number

/- Compare the rank abstraction used by the verifier with a separate
   field-by-field specification. Quantification over Fin includes every
   exponent and fraction, not just the numeric literals in one file. -/
structure Binary64 where
  sign : Bool
  exponent : Fin 2048
  fraction : Fin 4503599627370496

namespace Binary64

def magnitude (x : Binary64) : Nat :=
  4503599627370496 * x.exponent.val + x.fraction.val

def number (x : Binary64) : JSNum := JSNum.decode x.sign x.magnitude

def IsNaN (x : Binary64) : Prop :=
  x.exponent.val = 2047 ∧ x.fraction.val ≠ 0

def IsZero (x : Binary64) : Prop :=
  x.exponent.val = 0 ∧ x.fraction.val = 0

def SmallerMagnitude (x y : Binary64) : Prop :=
  x.exponent.val < y.exponent.val ∨
  (x.exponent.val = y.exponent.val ∧ x.fraction.val < y.fraction.val)

def Equal (x y : Binary64) : Prop :=
  ¬ x.IsNaN ∧ ¬ y.IsNaN ∧
  ((x.IsZero ∧ y.IsZero) ∨ (x.sign = y.sign ∧
    x.exponent = y.exponent ∧ x.fraction = y.fraction))

def Below (x y : Binary64) : Prop :=
  ¬ x.IsNaN ∧ ¬ y.IsNaN ∧
    ((x.sign = true ∧ y.sign = false ∧ ¬ (x.IsZero ∧ y.IsZero)) ∨
     (x.sign = false ∧ y.sign = false ∧ SmallerMagnitude x y) ∨
     (x.sign = true ∧ y.sign = true ∧ SmallerMagnitude y x))

-- Prove lexicographic order with a symbolic radix, avoiding case splits
-- proportional to the number of possible fraction fields.
private theorem packed_lt {a b c d base : Nat} (hb : b < base) (hd : d < base) :
    base * a + b < base * c + d ↔ a < c ∨ a = c ∧ b < d := by
  rcases Nat.lt_trichotomy a c with lt | eq | gt
  · have h := Nat.mul_le_mul_left base lt
    rw [Nat.mul_succ] at h
    omega
  · subst c; simp
  · have h := Nat.mul_le_mul_left base gt
    rw [Nat.mul_succ] at h
    omega

theorem nan_iff (x : Binary64) :
    x.magnitude > 0x7ff0000000000000 ↔ x.IsNaN := by
  change 4503599627370496 * 2047 + 0 < _ ↔ _
  unfold magnitude IsNaN
  rw [packed_lt (by decide) x.fraction.isLt]
  omega

theorem zero_iff (x : Binary64) : x.magnitude = 0 ↔ x.IsZero := by
  simp [magnitude, IsZero, Nat.mul_eq_zero]

theorem mag_lt (x y : Binary64) :
    x.magnitude < y.magnitude ↔ SmallerMagnitude x y :=
  packed_lt x.fraction.isLt y.fraction.isLt

theorem mag_eq (x y : Binary64) :
    x.magnitude = y.magnitude ↔ x.exponent = y.exponent ∧ x.fraction = y.fraction := by
  have h := mag_lt x y
  have k := mag_lt y x
  unfold SmallerMagnitude at *
  omega

theorem decode_nan (x : Binary64) : x.number = .nan ↔ x.IsNaN := by
  unfold number JSNum.decode
  split <;> simp_all [nan_iff]

theorem equal_spec (x y : Binary64) : x.number.eq y.number = true ↔ Equal x y := by
  by_cases hx : x.IsNaN
  · simp [(decode_nan x).mpr hx, Equal, hx]
  by_cases hy : y.IsNaN
  · rw [(decode_nan y).mpr hy]
    cases x.number <;> simp [Equal, hy]
  cases h : x.sign <;> cases k : y.sign <;>
    simp [number, JSNum.decode, nan_iff, hx, hy, Equal, h, k, ← zero_iff, ← mag_eq] <;> omega

theorem below_spec (x y : Binary64) : x.number.lt y.number = true ↔ Below x y := by
  by_cases hx : x.IsNaN
  · simp [(decode_nan x).mpr hx, Below, hx]
  by_cases hy : y.IsNaN
  · rw [(decode_nan y).mpr hy]
    cases x.number <;> simp [Below, hy]
  cases h : x.sign <;> cases k : y.sign <;>
    simp [number, JSNum.decode, nan_iff, hx, hy, Below, h, k, ← zero_iff, ← mag_lt] <;> omega

theorem le_spec (x y : Binary64) :
    x.number.le y.number = true ↔ Below x y ∨ Equal x y := by
  rw [← below_spec, ← equal_spec]
  cases x.number <;> cases y.number <;> simp <;> omega

theorem negate_spec (x : Binary64) :
    x.number.neg = ({x with sign := !x.sign} : Binary64).number :=
  JSNum.flip_sign x.sign x.magnitude

end Binary64
