import TextUnit
import Quoted

/- ECMA-262 22.1.3.4 and 11.1.3–4. The argument is an index into UTF-16
   code units. A valid pair begins with a lead and consumes its trail.
   A read starting on a trail always observes that unit by itself. -/
namespace JSText

def Pair (c d : UInt16) : Prop :=
  0xd800 ≤ c.toNat ∧ c.toNat < 0xdc00 ∧
    0xdc00 ≤ d.toNat ∧ d.toNat < 0xe000

instance (c d : UInt16) : Decidable (Pair c d) := by
  unfold Pair
  infer_instance

def joinPair (c d : UInt16) : Nat :=
  0x10000 + (c.toNat - 0xd800) * 1024 + (d.toNat - 0xdc00)

def pointValue (c : UInt16) : Option UInt16 → Nat
  | none => c.toNat
  | some d => if Pair c d then joinPair c d else c.toNat

def point? (s : Units) (offset : Offset) : Option Nat :=
  match offset with
  | .integer (.ofNat k) => s[k]?.map fun c => pointValue c s[k+1]?
  | _ => none

def codePointAt (s : Units) (pos : JSNumber) : Option JSNumber :=
  (point? s pos.offset).map fun (n : Nat) => JSNumber.fromBig n

theorem joinPair_range {c d : UInt16} (ok : Pair c d) :
    0x10000 ≤ joinPair c d ∧ joinPair c d ≤ 0x10ffff := by
  unfold Pair at ok
  unfold joinPair
  omega

theorem pointValue_range (c : UInt16) (next : Option UInt16) :
    pointValue c next ≤ 0x10ffff := by
  have small : c.toNat < 65536 := c.toNat_lt
  cases next with
  | none => simp only [pointValue]; omega
  | some d =>
    by_cases h : Pair c d
    · rw [pointValue, ite_eq_left h]
      exact (joinPair_range h).2
    · rw [pointValue, ite_eq_right h]
      omega

theorem pointValue_pair (c : UInt16) (next : Option UInt16) :
    0x10000 ≤ pointValue c next ↔ ∃ d, next = some d ∧ Pair c d := by
  have small : c.toNat < 65536 := c.toNat_lt
  cases next with
  | none => simp [pointValue, Nat.not_le.mpr small]
  | some d =>
    by_cases h : Pair c d
    · simp [pointValue, h, (joinPair_range h).1]
    · simp [pointValue, h, Nat.not_le.mpr small]

theorem pointValue_single (c : UInt16) (next : Option UInt16) :
    pointValue c next = c.toNat ↔ ¬ ∃ d, next = some d ∧ Pair c d := by
  have small : c.toNat < 65536 := c.toNat_lt
  cases next with
  | none => simp [pointValue]
  | some d =>
    by_cases h : Pair c d
    · have lo := (joinPair_range h).1
      simp [pointValue, h, show joinPair c d ≠ c.toNat by omega]
    · simp [pointValue, h]

theorem point_iff (s : Units) (offset : Offset) (n : Nat) :
    point? s offset = some n ↔ ∃ k : Nat, offset = .integer k ∧
      ∃ c, s[k]? = some c ∧ pointValue c s[k+1]? = n := by
  cases offset with
  | below | above => simp [point?]
  | integer z => cases z <;> simp [point?, Int.ofNat_inj, Option.map_eq_some_iff]

theorem point_missing (s : Units) (offset : Offset) :
    point? s offset = none ↔ ¬ ∃ k : Nat, offset = .integer k ∧ k < s.length := by
  cases offset with
  | below | above => simp [point?]
  | integer z => cases z <;> simp [point?, Int.ofNat_inj]

theorem point_range {s : Units} {offset : Offset} {n : Nat} (h : point? s offset = some n) :
    n ≤ 0x10ffff := by
  obtain ⟨k, _, c, _, rfl⟩ := (point_iff ..).mp h
  exact pointValue_range c _

theorem codePointAt_missing (s : Units) (pos : JSNumber) :
    codePointAt s pos = none ↔ ¬ ∃ k : Nat, pos.offset = .integer k ∧ k < s.length := by
  simp [codePointAt, point_missing]

theorem codePointAt_empty (s : Units) (pos : JSNumber) :
    codePointAt s pos = none ↔ charAt s pos = [] := by
  rw [codePointAt_missing, charAt_empty]

private theorem readBack {α β γ : Type} (v : Option α)
    (box : α → β) (read : β → Option γ) (exactValue : α → γ)
    (ok : ∀ n, v = some n → read (box n) = some (exactValue n)) :
    (v.map box).bind read = v.map exactValue := by
  cases v with
  | none => rfl
  | some n => exact ok n rfl

theorem codePointAt_exact (s : Units) (pos : JSNumber) :
    (codePointAt s pos).bind JSNumber.toBig? = (point? s pos.offset).map Int.ofNat :=
  readBack (point? s pos.offset) (fun (n : Nat) => JSNumber.fromBig n)
    JSNumber.toBig? Int.ofNat
    (fun n h => JSNumber.length_conversion n (Nat.lt_of_le_of_lt (point_range h) (by decide)))

theorem codePointAt_range {s : Units} {pos x : JSNumber} (hit : codePointAt s pos = some x) :
    ∃ n : Nat, n ≤ 0x10ffff ∧ x.ExactInteger n ∧ x.isNegZero = false := by
  obtain ⟨n, h, rfl⟩ := Option.map_eq_some_iff.mp hit
  have hi := point_range h
  exact ⟨n, hi, JSNumber.fromBig_exact _ (by simp; omega), rfl⟩

theorem codePointAt_valid {s : Units} {pos x : JSNumber} (hit : codePointAt s pos = some x) :
    x.raw.Valid := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hit
  exact JSNumber.valid_fromBig _

theorem codePointAt_pair (s : Units) (pos : JSNumber) (k : Nat) (c d : UInt16)
    (atPos : pos.offset = .integer k) (first : s[k]? = some c)
    (second : s[k+1]? = some d) (pair : Pair c d) :
    codePointAt s pos = some (JSNumber.fromBig (joinPair c d)) := by
  simp [codePointAt, atPos, point?, first, second, pointValue, pair]

theorem codePointAt_single (s : Units) (pos : JSNumber) (k : Nat) (c : UInt16)
    (atPos : pos.offset = .integer k) (first : s[k]? = some c)
    (single : ¬ ∃ d, s[k+1]? = some d ∧ Pair c d) :
    codePointAt s pos = some (charCodeAt s pos) := by
  simp [codePointAt, atPos, point?, first, (pointValue_single ..).mpr single, charCodeAt, codeUnit?]

theorem codePointAt_trail (s : Units) (pos : JSNumber) (k : Nat) (c : UInt16)
    (atPos : pos.offset = .integer k) (first : s[k]? = some c) (trail : 0xdc00 ≤ c.toNat) :
    codePointAt s pos = some (charCodeAt s pos) :=
  codePointAt_single s pos k c atPos first (by simp [Pair, Nat.not_lt.mpr trail])

theorem codePointAt_final (s : Units) (pos : JSNumber) (k : Nat) (c : UInt16)
    (atPos : pos.offset = .integer k) (first : s[k]? = some c) (last : k + 1 = s.length) :
    codePointAt s pos = some (charCodeAt s pos) :=
  codePointAt_single s pos k c atPos first (by simp [last])

theorem codePointAt_default (s : Units) {pos : JSNumber}
    (h : pos = .nan ∨ pos = .ord 0 ∨ pos = .negZero) :
    codePointAt s pos = codePointAt s (.ord 0) := by
  rcases h with rfl | rfl | rfl <;> simp [codePointAt]

theorem codePointAt_infinite (s : Units) (negative : Bool) :
    codePointAt s (JSNumber.ord (JSNum.signed negative Rounding.infinity)) = none :=
  (codePointAt_empty ..).mpr (charAt_infinite s negative).1

theorem codePointAt_negative (s : Units) (pos : JSNumber) (z : Int)
    (h : pos.offset = .integer z) (negative : z < 0) :
    codePointAt s pos = none :=
  (codePointAt_empty ..).mpr (charAt_negative s pos z h negative).1

@[simp] theorem codePointAt_nan (s : Units) :
    codePointAt s .nan = codePointAt s (.ord 0) :=
  codePointAt_default s (.inl rfl)

@[simp] theorem codePointAt_negZero (s : Units) :
    codePointAt s .negZero = codePointAt s (.ord 0) :=
  codePointAt_default s (.inr (.inr rfl))

@[simp] theorem codePointAt_minus_one (s : Units) :
    codePointAt s (JSNumber.ord 0x3ff0000000000000).neg = none :=
  codePointAt_negative s _ _ JSNumber.offset_prev (by decide)

theorem codePointAt_singleton (s : Units) (pos : JSNumber) :
    codePointAt (charAt s pos) (.ord 0) =
      if (charAt s pos).isEmpty then none else some (charCodeAt s pos) := by
  unfold codePointAt charAt charCodeAt
  rw [JSNumber.offset_zero]
  cases codeUnit? s pos.offset <;> rfl

theorem codePointAt_isNone (s : Units) (pos : JSNumber) :
    (codePointAt s pos).isNone = (charCodeAt s pos).raw.isNaN := by
  rw [← empty_charAt]
  apply Bool.eq_iff_iff.mpr
  simp only [Option.isNone_iff_eq_none, List.isEmpty_iff, codePointAt_empty]

@[grind →] theorem codePointAt_hit {s : Units} {pos x : JSNumber}
    (hit : codePointAt s pos = some x) :
    x.raw.Valid ∧ (charCodeAt s pos).raw.isNaN = false := by
  exact ⟨codePointAt_valid hit, by rw [← codePointAt_isNone, hit]; rfl⟩

@[grind =] theorem codePointAt_raw (s : Units) (pos : JSNumber) :
    (charCodeAt s pos).raw = .nan ↔ codePointAt s pos = none := by
  rw [codePointAt_empty, ← charCodeAt_nan]
  cases charCodeAt s pos <;> simp

@[grind →] theorem codePointAt_single_hit {s : Units} {p x : JSNumber}
    (hit : codePointAt (charAt s p) (.ord 0) = some x) :
    charCodeAt s p = x ∧ x.raw.Valid := by
  refine ⟨?_, codePointAt_valid hit⟩
  rw [codePointAt_singleton] at hit
  split at hit
  · cases hit
  · exact Option.some.inj hit

@[grind →] theorem codePointAt_single_miss {s : Units} {p : JSNumber}
    (miss : codePointAt (charAt s p) (.ord 0) = none) :
    charCodeAt s p = .nan := by
  rw [charCodeAt_nan]
  rw [codePointAt_singleton] at miss
  split at miss
  · exact List.isEmpty_iff.mp (by assumption)
  · cases miss

@[simp] theorem charCodeAt_nan_pos (s : Units) :
    charCodeAt s .nan = charCodeAt s (.ord 0) := by
  simp [charCodeAt]

@[simp] theorem charCodeAt_negZero_pos (s : Units) :
    charCodeAt s .negZero = charCodeAt s (.ord 0) := by
  simp [charCodeAt]

@[grind =] theorem codePointAt_isolated (s : Units) (p : JSNumber) :
    codePointAt (charAt s p) (.ord 0) =
      if (charCodeAt s p).raw.isNaN then none else some (charCodeAt s p) := by
  rw [codePointAt_singleton, empty_charAt]


-- Test the code point reader against the independent TypeScript literal
-- encoder. This also covers an isolated surrogate represented by an escape.
theorem point_roundtrip (n : Nat) (valid : n ≤ 0x10ffff) :
    point? (Source.codeUnits n) (.integer 0) = some n := by
  by_cases small : n < 0x10000
  · obtain ⟨c, units, eq⟩ := List.map_eq_singleton_iff.mp (Source.single_unit n small)
    rw [units]
    exact congrArg some eq
  · obtain ⟨a, b, mapped, ha, la, hb, lb, eq⟩ :=
      Source.surrogate_pair n (Nat.le_of_not_lt small) valid
    obtain ⟨c, tail, units, rfl, rest⟩ := List.map_eq_cons_iff.mp mapped
    obtain ⟨d, rfl, rfl⟩ := List.map_eq_singleton_iff.mp rest
    have ok : Pair c d := ⟨ha, la, hb, lb⟩
    rw [units]
    change some (pointValue c (some d)) = some n
    rw [pointValue, ite_eq_left ok]
    exact congrArg some eq

theorem codePointAt_roundtrip (n : Nat) (valid : n ≤ 0x10ffff) :
    (codePointAt (Source.codeUnits n) (.ord 0)).bind JSNumber.toBig? = some (Int.ofNat n) := by
  rw [codePointAt_exact, JSNumber.offset_zero, point_roundtrip n valid]
  rfl

-- At any position, encoding the value again reconstructs exactly the
-- consumed units. This holds for ill-formed UTF-16 inputs as well.
theorem joinPair_units {c d : UInt16} (pair : Pair c d) :
    Source.codeUnits (joinPair c d) = [c, d] := by
  have lo := (joinPair_range pair).1
  rw [Source.codeUnits, ite_eq_right (Nat.not_lt.mpr lo)]
  unfold Pair at pair
  unfold joinPair
  simp only [List.cons.injEq, and_true]
  constructor <;> apply UInt16.toNat_inj.mp <;> rw [UInt16.toNat_ofNat'] <;> omega

theorem pointValue_units (c : UInt16) (next : Option UInt16) :
    Source.codeUnits (pointValue c next) =
      if 0x10000 ≤ pointValue c next then c :: next.toList else [c] := by
  have small : c.toNat < 0x10000 := c.toNat_lt
  have unit : Source.codeUnits c.toNat = [c] := by simp [Source.codeUnits, small]
  cases next with
  | none => simpa [pointValue, Nat.not_le.mpr small] using unit
  | some d =>
    by_cases ok : Pair c d
    · simp only [pointValue, ite_eq_left ok, ite_eq_left (joinPair_range ok).1]
      exact joinPair_units ok
    · simp only [pointValue, ite_eq_right ok, ite_eq_right (Nat.not_le.mpr small)]
      exact unit

theorem codePointAt_end (s : Units) (valid : Valid s) :
    codePointAt s (JSNumber.fromBig s.length) = none := by
  have exactPos := JSNumber.fromBig_exact (s.length : Int) (Nat.le_of_lt valid)
  rw [codePointAt_missing, JSNumber.offset_integer _ exactPos]
  simp only [Offset.integer.injEq]; grind

@[simp] theorem codePointAt_unit (s : Units) (p : JSNumber) :
    codePointAt (charAt s p) (.ord 0) =
      match charCodeAt s p with
      | .nan => none
      | x => some x := by
  rw [codePointAt_isolated]
  cases charCodeAt s p <;> rfl

@[grind =] theorem charCodeAt_raw_empty (s : Units) (p : JSNumber) :
    (charCodeAt s p).raw = .nan ↔ charCodeAt s p = .nan := by
  cases charCodeAt s p <;> simp

@[grind =] theorem charCodeAt_identical (s : Units) (p : JSNumber) :
    (charCodeAt s p).same (charCodeAt s p) = true :=
  JSNumber.same_self _

grind_pattern charCodeAt_valid => charCodeAt s pos

-- The returned Number has an actual binary64 encoding. Decoding its
-- integer value and encoding it as UTF-16 recovers the units from the
-- requested position, including a lone surrogate in a malformed string.
theorem codePointAt_encoding {s : Units} {p x : JSNumber} (hit : codePointAt s p = some x) :
    ∃ (raw : Binary64) (k : Nat) (c : UInt16) (n : Nat),
      raw.value = x ∧ p.offset = .integer k ∧ s[k]? = some c ∧
      x.toBig? = some (Int.ofNat n) ∧ n ≤ 0x10ffff ∧
      Source.codeUnits n = if 0x10000 ≤ n then c :: s[k+1]?.toList else [c] := by
  obtain ⟨raw, encoded⟩ := (Binary64.represents_iff x).mp (codePointAt_valid hit)
  obtain ⟨n, atPoint, _⟩ := Option.map_eq_some_iff.mp hit
  have read := codePointAt_exact s p
  rw [hit, atPoint, Option.bind_some, Option.map_some] at read
  obtain ⟨k, position, c, unit, value⟩ := (point_iff ..).mp atPoint
  refine ⟨raw, k, c, n, encoded, position, unit, read, point_range atPoint, ?_⟩
  rw [← value, pointValue_units]

end JSText
