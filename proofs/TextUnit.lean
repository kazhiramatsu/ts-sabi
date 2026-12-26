import NativeText
import Slice

/- ECMA-262 22.1.3.2–3. ToIntegerOrInfinity truncates towards zero.
   A negative integer never refers to the end of the sequence here.
   Both methods observe a single UTF-16 code unit, even a lone surrogate. -/
namespace JSText

def codeUnit? (s : Units) : Offset → Option UInt16
  | .integer (.ofNat k) => s[k]?
  | _ => none

def charAt (s : Units) (pos : JSNumber) : Units :=
  (codeUnit? s pos.offset).toList

def charCodeAt (s : Units) (pos : JSNumber) : JSNumber :=
  match codeUnit? s pos.offset with
  | none => .nan
  | some c => JSNumber.fromBig c.toNat

theorem codeUnit_iff (s : Units) (offset : Offset) (c : UInt16) :
    codeUnit? s offset = some c ↔ ∃ k : Nat, offset = .integer k ∧ s[k]? = some c := by
  cases offset with
  | below | above => simp [codeUnit?]
  | integer z => cases z <;> simp [codeUnit?, Int.ofNat_inj]

theorem codeUnit_missing (s : Units) (offset : Offset) :
    codeUnit? s offset = none ↔ ¬ ∃ k : Nat, offset = .integer k ∧ k < s.length := by
  cases offset with
  | below | above => simp [codeUnit?]
  | integer z => cases z <;> simp [codeUnit?, Int.ofNat_inj]

theorem charAt_iff (s : Units) (pos : JSNumber) (c : UInt16) :
    charAt s pos = [c] ↔ ∃ k : Nat, pos.offset = .integer k ∧ s[k]? = some c := by
  rw [← codeUnit_iff, charAt]
  cases codeUnit? s pos.offset <;> simp

theorem charAt_empty (s : Units) (pos : JSNumber) :
    charAt s pos = [] ↔ ¬ ∃ k : Nat, pos.offset = .integer k ∧ k < s.length := by
  rw [← codeUnit_missing, charAt]
  cases codeUnit? s pos.offset <;> simp

-- 16-bit units convert to exact binary64 integers. Conversion back
-- to bigint recovers the original unsigned value, including 0 and 65535.
theorem charCodeAt_exact (s : Units) (pos : JSNumber) :
    (charCodeAt s pos).toBig? =
      (codeUnit? s pos.offset).map (fun c => Int.ofNat c.toNat) := by
  unfold charCodeAt
  cases codeUnit? s pos.offset with
  | none => rfl
  | some c =>
    exact JSNumber.length_conversion _ (Nat.lt_trans c.toNat_lt (by decide))

theorem charCodeAt_iff (s : Units) (pos : JSNumber) (c : UInt16) :
    (charCodeAt s pos).toBig? = some (Int.ofNat c.toNat) ↔ charAt s pos = [c] := by
  rw [charCodeAt_exact, charAt]
  cases codeUnit? s pos.offset <;> simp [Int.ofNat_inj, UInt16.toNat_inj]

theorem charCodeAt_range (s : Units) (pos : JSNumber) :
    charCodeAt s pos = .nan ∨ ∃ n : Nat, n < 65536 ∧
      (charCodeAt s pos).ExactInteger n ∧ (charCodeAt s pos).isNegZero = false := by
  unfold charCodeAt
  cases codeUnit? s pos.offset with
  | none => exact .inl rfl
  | some c =>
    have h : c.toNat < 65536 := c.toNat_lt
    exact .inr ⟨c.toNat, h, JSNumber.fromBig_exact _ (by simp; omega), rfl⟩

@[simp] theorem charCodeAt_nan (s : Units) (pos : JSNumber) :
    charCodeAt s pos = .nan ↔ charAt s pos = [] := by
  unfold charAt charCodeAt
  cases codeUnit? s pos.offset <;> simp [JSNumber.fromBig]

theorem charCodeAt_raw_nan (s : Units) (pos : JSNumber) :
    (charCodeAt s pos).raw.isNaN = (charAt s pos == []) := by
  unfold charAt charCodeAt
  cases codeUnit? s pos.offset <;> rfl

@[simp] theorem empty_charAt (s : Units) (pos : JSNumber) :
    (charAt s pos).isEmpty = (charCodeAt s pos).raw.isNaN := by
  rw [charCodeAt_raw_nan, List.beq_nil_eq]

@[simp] theorem charCodeAt_valid (s : Units) (pos : JSNumber) :
    (charCodeAt s pos).raw.Valid := by
  unfold charCodeAt
  cases codeUnit? s pos.offset with
  | none => exact JSNum.valid_nan
  | some _ => exact JSNumber.valid_fromBig _

theorem charAt_length (s : Units) (pos : JSNumber) :
    (charAt s pos).length ≤ 1 := by
  unfold charAt
  cases codeUnit? s pos.offset <;> simp

@[simp] theorem charAt_valid (s : Units) (pos : JSNumber) :
    (charAt s pos).length < limit :=
  Nat.lt_of_le_of_lt (charAt_length ..) (by decide)

theorem charAt_substring (s : Units) (pos : JSNumber) (z : Int)
    (atPos : pos.offset = .integer z) :
    charAt s pos = Offset.substring s (.integer z) (.integer (z + 1)) := by
  rw [charAt, atPos]
  cases z with
  | negSucc k =>
    have h : (Int.negSucc k + 1).toNat = 0 := by omega
    simp [codeUnit?, Offset.substring, Offset.absolute, h]
  | ofNat k =>
    by_cases lt : k < s.length
    · simp [codeUnit?, Offset.substring, Offset.absolute, Nat.min_eq_right (Nat.le_of_lt lt),
        Nat.min_eq_right (show k + 1 ≤ s.length from lt), List.take_add_one,
        Nat.min_eq_left (Nat.le_of_lt lt)]
    · have ge : s.length ≤ k := Nat.le_of_not_lt lt
      simp [codeUnit?, Offset.substring, Offset.absolute, Nat.min_eq_left ge,
        Nat.min_eq_left (Nat.le_succ_of_le ge), ge]

-- JavaScript converts an omitted or undefined argument to NaN.
-- The TypeScript library signature itself requires a number argument.
theorem charAt_default (s : Units) {pos : JSNumber}
    (h : pos = .nan ∨ pos = .ord 0 ∨ pos = .negZero) :
    charAt s pos = s[0]?.toList ∧
      charCodeAt s pos = ((s[0]?).map (fun c => JSNumber.fromBig c.toNat)).getD .nan := by
  have off : pos.offset = .integer 0 := by rcases h with rfl | rfl | rfl <;> simp
  rw [charAt, charCodeAt, off]
  cases s <;> exact ⟨rfl, rfl⟩

theorem charAt_infinite (s : Units) (negative : Bool) :
    let pos := JSNumber.ord (JSNum.signed negative Rounding.infinity)
    charAt s pos = [] ∧ charCodeAt s pos = .nan := by
  dsimp only
  rw [charAt, charCodeAt, JSNumber.offset_infinite]
  cases negative <;> exact ⟨rfl, rfl⟩

theorem charAt_negative (s : Units) (pos : JSNumber) (z : Int)
    (h : pos.offset = .integer z) (negative : z < 0) :
    charAt s pos = [] ∧ charCodeAt s pos = .nan := by
  rw [charCodeAt_nan, charAt_empty, h]
  simp only [Offset.integer.injEq]
  grind

-- A second read observes the same unit, or the same out-of-range result.
@[simp] theorem charAt_reread (s : Units) (pos : JSNumber) :
    charAt (charAt s pos) (.ord 0) = charAt s pos := by
  unfold charAt
  rw [JSNumber.offset_zero]
  cases codeUnit? s pos.offset <;> rfl

@[simp] theorem charCodeAt_reread (s : Units) (pos : JSNumber) :
    charCodeAt (charAt s pos) (.ord 0) = charCodeAt s pos := by
  unfold charAt charCodeAt
  rw [JSNumber.offset_zero]
  cases codeUnit? s pos.offset <;> rfl

@[simp] theorem charAt_first (s : Units) : charAt s (.ord 0) = s.take 1 := by
  rw [charAt, JSNumber.offset_zero]
  cases s <;> rfl

@[simp] theorem substring_first (s : Units) :
    Offset.substring s (.integer 0) (.integer 1) = s.take 1 := by
  rw [← charAt_first]
  exact (charAt_substring _ _ 0 JSNumber.offset_zero).symm

theorem charAt_in_bounds (s : Units) (i : JSNumber) (ok : i.inBounds s.length = true) :
    charAt s i = [s[i.ordinal]?.getD default] := by
  obtain ⟨k, good, lt⟩ := (i.bounds_iff s.length).mp ok
  rw [i.index_value ((i.position_iff k).mpr good), charAt_iff]
  exact ⟨k, i.offset_position _ good, by simp [lt]⟩

@[grind =] theorem charAt_ord_in_bounds (s : Units) (r : Int)
    (integer : (JSNumber.ord r).isInteger = true) (ge : 0 ≤ r)
    (before : (JSNumber.ord r).before s.length = true) :
    charAt s (JSNumber.ord r) = [s[(JSNumber.ord r).ordinal]?.getD default] :=
  charAt_in_bounds s _ (by simp [integer, ge, before])

@[grind =] theorem charAt_negZero (s : Units) : charAt s .negZero = s.take 1 := by
  rw [charAt, JSNumber.offset_negzero]
  cases s <;> rfl

theorem charAt_nan (s : Units) : charAt s .nan = s.take 1 := by
  rw [charAt, JSNumber.offset_nan]
  cases s <;> rfl

@[simp] theorem charAt_minus_one (s : Units) :
    charAt s (JSNumber.ord 0x3ff0000000000000).neg = [] :=
  (charAt_negative s _ _ JSNumber.offset_prev (by decide)).1

@[simp] theorem charCodeAt_minus_one (s : Units) :
    charCodeAt s (JSNumber.ord 0x3ff0000000000000).neg = .nan :=
  (charAt_negative s _ _ JSNumber.offset_prev (by decide)).2

end JSText
