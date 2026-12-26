import NativeText
import ArrayMembership

/- ECMAScript StringIndexOf compares sequences of UTF-16 code units. A
   match may start between the halves of a surrogate pair. The empty
   pattern also matches at the position after the last code unit. -/
namespace Offset

@[simp] theorem absolute_zero (n : Nat) : absolute n (.integer 0) = 0 := by
  simp [absolute]

@[simp] theorem absolute_above (n : Nat) : absolute n .above = n := rfl

end Offset

namespace JSText

/-- An occurrence specified by a decomposition of the original string. -/
def occursAt (x p : Units) (i : Nat) : Prop :=
  ∃ left right : Units, left.length = i ∧ left ++ p ++ right = x

theorem occurs_iff (x p : Units) (i : Nat) :
    occursAt x p i ↔ i ≤ x.length ∧ startsWith (x.drop i) p = true := by
  constructor
  · rintro ⟨left, right, rfl, rfl⟩
    rw [List.append_assoc]
    exact ⟨by simp, (starts_iff ..).mpr ⟨right, by simp⟩⟩
  · rintro ⟨hi, hp⟩
    obtain ⟨right, h⟩ := (starts_iff ..).mp hp
    exact ⟨x.take i, right, by simp [Nat.min_eq_left hi],
      by rw [List.append_assoc, h, List.take_append_drop]⟩

theorem occurs_bound {x p : Units} {i : Nat} (h : occursAt x p i) :
    i + p.length ≤ x.length := by
  obtain ⟨left, right, rfl, rfl⟩ := h
  simp

-- Rephrase decomposition as equality of the code units at every offset
-- in the needle. The length bound matters even when the needle is empty.
theorem occurs_units (x p : Units) (i : Nat) :
    occursAt x p i ↔ i + p.length ≤ x.length ∧
      ∀ j, j < p.length → x[i + j]? = p[j]? := by
  constructor
  · intro h
    refine ⟨occurs_bound h, ?_⟩
    obtain ⟨left, right, rfl, rfl⟩ := h
    intro j hj
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right ..)]
    simpa using List.getElem?_append_left (l₁ := p) (l₂ := right) hj
  · rintro ⟨bound, units⟩
    have equal : (x.drop i).take p.length = p := by
      apply List.ext_getElem?
      intro j
      by_cases hj : j < p.length
      · rw [List.getElem?_take, ite_eq_left hj, List.getElem?_drop]
        exact units j hj
      · rw [List.getElem?_take, ite_eq_right hj, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
    apply (occurs_iff ..).mpr
    refine ⟨by omega, (starts_iff ..).mpr ⟨(x.drop i).drop p.length, ?_⟩⟩
    have split := List.take_append_drop p.length (x.drop i)
    rwa [equal] at split

theorem occurs_drop (x p : Units) (k j : Nat) (hk : k ≤ x.length) :
    occursAt (x.drop k) p j ↔ occursAt x p (k + j) := by
  rw [occurs_iff, occurs_iff, List.drop_drop, List.length_drop]
  exact and_congr_left fun _ => by omega

private theorem occurs_zero (x p : Units) :
    occursAt x p 0 ↔ startsWith x p = true := by simp [occurs_iff]

private theorem occurs_cons (c : UInt16) (x p : Units) (i : Nat) :
    occursAt (c :: x) p (i + 1) ↔ occursAt x p i := by simp [occurs_iff]

def scan (p : Units) : Units → Option Nat
  | [] => if p.isEmpty then some 0 else none
  | c :: xs => if startsWith (c :: xs) p then some 0 else (scan p xs).map Nat.succ

private theorem before_cons (c : UInt16) (x p : Units) (i : Nat) :
    (∀ j, j < i + 1 → ¬occursAt (c :: x) p j) ↔
      startsWith (c :: x) p = false ∧ ∀ j, j < i → ¬occursAt x p j := by
  constructor
  · intro h
    exact ⟨by simpa [occurs_zero] using h 0 (by omega),
      fun j hj => by simpa [occurs_cons] using h (j + 1) (by omega)⟩
  · rintro ⟨miss, before⟩ (_ | j) hj
    · simp [occurs_zero, miss]
    · exact fun h => before j (by omega) ((occurs_cons ..).mp h)

theorem scan_first (x p : Units) (i : Nat) :
    scan p x = some i ↔ occursAt x p i ∧ ∀ j, j < i → ¬occursAt x p j := by
  induction x generalizing i with
  | nil =>
    cases p <;> cases i <;> simp [scan, occurs_iff, startsWith]
  | cons c xs ih =>
    cases i with
    | zero =>
      cases h : startsWith (c :: xs) p <;> simp [scan, occurs_zero, h]
    | succ i =>
      rw [before_cons, occurs_cons]
      cases h : startsWith (c :: xs) p <;> simp [scan, h, ih, and_assoc]

@[simp] theorem scan_present (x p : Units) :
    (scan p x).isSome = includes x p := by
  induction x with
  | nil => cases p <;> simp [scan, includes]
  | cons c x ih =>
    cases h : startsWith (c :: x) p <;> simp [scan, h, ih, includes_cons]

def indexOf (x p : Units) (k : Offset) : Option Nat :=
  let start := Offset.absolute x.length k
  (scan p (x.drop start)).map (start + ·)

theorem indexOf_first (x p : Units) (k : Offset) (i : Nat) :
    indexOf x p k = some i ↔ Offset.absolute x.length k ≤ i ∧ occursAt x p i ∧
      ∀ j, Offset.absolute x.length k ≤ j → j < i → ¬occursAt x p j := by
  let start := Offset.absolute x.length k
  have le : start ≤ x.length := Offset.absolute_le ..
  change (scan p (x.drop start)).map (start + ·) = some i ↔ _
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨index, hit, rfl⟩
    obtain ⟨here, earlier⟩ := (scan_first ..).mp hit
    refine ⟨Nat.le_add_right .., (occurs_drop _ _ _ _ le).mp here, ?_⟩
    intro j hj lt
    change start ≤ j at hj
    have h := earlier (j - start) (by omega)
    simpa only [occurs_drop _ _ _ _ le, Nat.add_sub_of_le hj] using h
  · rintro ⟨ge, here, earlier⟩
    change start ≤ i at ge
    refine ⟨i - start, (scan_first ..).mpr ⟨?_, ?_⟩, Nat.add_sub_of_le ge⟩
    · rwa [occurs_drop _ _ _ _ le, Nat.add_sub_of_le ge]
    · intro j hj
      rw [occurs_drop _ _ _ _ le]
      exact earlier _ (Nat.le_add_right ..) (by omega)

theorem suffix_substring (x : Units) (k : Offset) :
    Offset.substring x k .above = x.drop (Offset.absolute x.length k) := by
  have le := Offset.absolute_le x.length k
  simp only [Offset.substring, show Offset.absolute x.length .above = x.length from rfl,
    Nat.max_eq_right le, Nat.min_eq_left le, List.take_length]

@[simp] theorem substring_all (x : Units) : Offset.substring x (.integer 0) .above = x := by
  simp [suffix_substring]

@[simp] theorem indexOf_present (x p : Units) (k : Offset) :
    (indexOf x p k).isSome = includes (Offset.substring x k .above) p := by
  simp [suffix_substring, indexOf]

theorem indexOf_exists (x p : Units) (k : Offset) :
    (indexOf x p k).isSome = true ↔
      ∃ j, Offset.absolute x.length k ≤ j ∧ occursAt x p j := by
  let start := Offset.absolute x.length k
  have le : start ≤ x.length := Offset.absolute_le ..
  rw [indexOf_present, suffix_substring, includes_iff]
  constructor
  · rintro ⟨left, right, h⟩
    exact ⟨start + left.length, Nat.le_add_right ..,
      (occurs_drop _ _ _ _ le).mp ⟨left, right, rfl, h⟩⟩
  · rintro ⟨j, hj, hit⟩
    change start ≤ j at hj
    have h : occursAt (x.drop start) p (j - start) := by
      rwa [occurs_drop _ _ _ _ le, Nat.add_sub_of_le hj]
    obtain ⟨left, right, _, split⟩ := h
    exact ⟨left, right, split⟩

theorem indexOf_none (x p : Units) (k : Offset) :
    indexOf x p k = none ↔
      ∀ j, Offset.absolute x.length k ≤ j → ¬occursAt x p j := by
  simpa [-indexOf_present] using not_congr (indexOf_exists x p k)

-- String lengths below 2^53 allow the one-past-the-end match as well as
-- positions of actual code units to be returned without binary64 rounding.
theorem indexOf_exact (x p : Units) (k : Offset) (valid : Valid x) :
    (Locate.indexNumber (indexOf x p k)).toBig? =
      some (((indexOf x p k).map Int.ofNat).getD (-1)) := by
  apply Locate.index_exact
  intro i hi
  have bound := occurs_bound ((indexOf_first ..).mp hi).2.1
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right ..) bound) valid

theorem indexOf_position (x p : Units) (k : Offset) (i : Nat) (valid : Valid x) :
    (Locate.indexNumber (indexOf x p k)).toBig? = some (Int.ofNat i) ↔
      Offset.absolute x.length k ≤ i ∧ occursAt x p i ∧
        ∀ j, Offset.absolute x.length k ≤ j → j < i → ¬occursAt x p j := by
  rw [indexOf_exact _ _ _ valid, ← indexOf_first]
  cases indexOf x p k <;> simp <;> omega

theorem indexOf_sentinel (x p : Units) (k : Offset) :
    Locate.indexNumber (indexOf x p k) = .ord (-0x3ff0000000000000) ↔
      ∀ j, Offset.absolute x.length k ≤ j → ¬occursAt x p j := by
  rw [← indexOf_none]
  cases indexOf x p k with
  | none => exact iff_of_true rfl rfl
  | some i =>
    have h := Locate.index_nonneg (some i)
    constructor
    · intro eq
      rw [eq] at h
      contradiction
    · intro eq
      contradiction

def SearchResult (x p : Units) (k : Offset) (result : JSNumber) : Prop :=
  (result = .ord (-0x3ff0000000000000) ∧
    ∀ j, Offset.absolute x.length k ≤ j → ¬occursAt x p j) ∨
  ∃ i, result = .fromBig (Int.ofNat i) ∧ Offset.absolute x.length k ≤ i ∧
    occursAt x p i ∧ ∀ j, Offset.absolute x.length k ≤ j → j < i → ¬occursAt x p j

theorem indexOf_result (x p : Units) (k : Offset) (result : JSNumber) :
    Locate.indexNumber (indexOf x p k) = result ↔ SearchResult x p k result := by
  simp only [SearchResult, ← indexOf_none, ← indexOf_first]
  cases indexOf x p k <;> simp [Locate.indexNumber, eq_comm]

theorem indexOf_start (x p : Units) (k : Offset) :
    indexOf x p k = some (Offset.absolute x.length k) ↔
      startsWith (Offset.substring x k .above) p = true := by
  rw [indexOf_first, occurs_iff, suffix_substring]
  simp [Offset.absolute_le]
  omega

@[simp] theorem indexOf_empty (x : Units) (k : Offset) :
    indexOf x [] k = some (Offset.absolute x.length k) :=
  (indexOf_start ..).mpr ((starts_iff ..).mpr ⟨_, rfl⟩)

@[simp] theorem indexOf_above (x p : Units) :
    indexOf x p .above = if p.isEmpty then some x.length else none := by
  cases p <;> simp [indexOf, Offset.absolute, scan]

@[simp] theorem indexOf_zero (x p : Units) :
    indexOf x p (.integer 0) = scan p x := by simp [indexOf, Offset.absolute]

@[simp] theorem indexOf_below (x p : Units) :
    indexOf x p .below = scan p x := by simp [indexOf, Offset.absolute]

@[simp] theorem indexOf_negative (x p : Units) (z : Int) (h : z < 0) :
    indexOf x p (.integer z) = scan p x := by
  simp [indexOf, (Offset.clamp_negative x.length z h).2]

@[simp] theorem scan_empty (x : Units) : scan [] x = some 0 := by
  rw [scan_first, occurs_zero]
  exact ⟨(starts_iff ..).mpr ⟨x, rfl⟩, by simp⟩

@[simp] theorem scan_self (x : Units) : scan x x = some 0 := by
  simp [scan_first, occurs_zero]

@[simp] theorem scan_append (x y : Units) : scan x (x ++ y) = some 0 := by
  simp [scan_first, occurs_zero]

theorem indexOf_infinite (x p : Units) (neg : Bool) :
    indexOf x p (JSNumber.ord (JSNum.signed neg Rounding.infinity)).offset =
      if neg then scan p x else if p.isEmpty then some x.length else none := by
  rw [JSNumber.offset_infinite]
  cases neg <;> simp

theorem indexOf_nan (x p : Units) :
    indexOf x p JSNumber.nan.offset = scan p x := by simp

theorem indexOf_signed_zero (x p : Units) :
    indexOf x p JSNumber.negZero.offset = indexOf x p (JSNumber.ord 0).offset := by simp

@[simp] theorem indexNumber_same (i : Nat) (n : Int) :
    (Locate.indexNumber (some i)).same (JSNumber.fromBig n) =
      (JSNumber.fromBig i).same (JSNumber.fromBig n) := rfl

private theorem positive_rank (i : Nat) :
    0 < Rounding.round ((i + 1) * JSNum.scale) 1 := by
  have h := Rounding.round_mono (by decide : 0 < 1)
    (Nat.mul_le_mul_right JSNum.scale (by omega : 1 ≤ i + 1))
  exact Nat.lt_of_lt_of_le (by decide +kernel) h

private theorem rank_nat (n : Nat) :
    (Locate.indexNumber (some n)).raw = .ord (Rounding.round (n * JSNum.scale) 1) := by
  simp [Locate.indexNumber, JSNumber.fromBig, JSNum.signed,
    Int.not_lt.mpr (Int.natCast_nonneg n)]

private theorem indexNumber_zero (i : Option Nat) :
    (Locate.indexNumber i).raw.eq (.ord 0) = true ↔ i = some 0 := by
  cases i with
  | none => decide
  | some n =>
    rw [rank_nat, JSNum.eq_ord, beq_iff_eq, Int.natCast_eq_zero, Option.some.injEq]
    cases n with
    | zero => simp
    | succ n => exact iff_of_false (Nat.ne_of_gt (positive_rank n)) (Nat.succ_ne_zero _)

@[simp] theorem scan_at_zero (x p : Units) :
    (Locate.indexNumber (scan p x)).raw.eq (.ord 0) = startsWith x p := by
  apply Bool.eq_iff_iff.mpr
  rw [indexNumber_zero, scan_first, occurs_zero]
  simp

private theorem suffix_valid (x : Units) (k : Offset) (valid : Valid x) :
    Valid (Offset.substring x k .above) := by
  rw [suffix_substring]
  rw [Valid, List.length_drop]
  exact Nat.lt_of_le_of_lt (Nat.sub_le ..) valid

theorem scan_bound (x p : Units) (i : Nat) (hit : scan p x = some i) (valid : Valid x) :
    i < 2 ^ 53 := by
  have bound := occurs_bound ((scan_first ..).mp hit).1
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right ..) bound) valid

@[simp] theorem scan_integer (x p : Units) (valid : x.length < limit) :
    (Locate.indexNumber (scan p x)).isInteger = true := by
  cases h : scan p x with
  | none => decide +kernel
  | some i => exact JSNumber.integer_fromBig _ (Nat.le_of_lt (scan_bound x p i h valid))

@[simp] theorem scan_suffix_integer (x p : Units) (k : Offset) (valid : x.length < limit) :
    (Locate.indexNumber (scan p (Offset.substring x k .above))).isInteger = true :=
  scan_integer _ p (suffix_valid x k valid)

@[simp] theorem scan_roundtrip (x p : Units) (valid : x.length < limit) :
    JSNumber.fromBig (Locate.indexNumber (scan p x)).asInt = Locate.indexNumber (scan p x) := by
  cases h : scan p x with
  | none => decide +kernel
  | some i =>
    change JSNumber.fromBig (JSNumber.fromBig i).asInt = JSNumber.fromBig i
    rw [JSNumber.asInt_fromBig i (Nat.le_of_lt (scan_bound x p i h valid))]

@[simp] theorem indexNumber_same_sentinel (i : Option Nat) :
    (Locate.indexNumber i).same (JSNumber.ord 0x3ff0000000000000).neg = !i.isSome := by
  cases i with
  | none => rfl
  | some n =>
    have sign := Locate.index_nonneg (some n)
    apply decide_eq_false
    intro eq
    rw [eq] at sign
    contradiction

theorem indexOf_shift (x p : Units) (k : Offset) :
    indexOf x p k = (scan p (Offset.substring x k .above)).map
      (Offset.absolute x.length k + ·) := by
  rw [suffix_substring, indexOf]

@[simp] theorem indexOf_add_start (x p : Units) (k : Offset) (valid : x.length < limit)
    (found : includes (Offset.substring x k .above) p = true) :
    JSNumber.fromBig ((Offset.absolute x.length k : Int) +
      (Locate.indexNumber (scan p (Offset.substring x k .above))).asInt) =
      Locate.indexNumber (indexOf x p k) := by
  obtain ⟨i, hit⟩ := Option.isSome_iff_exists.mp ((scan_present _ _).trans found)
  have small := scan_bound _ _ _ hit (suffix_valid x k valid)
  rw [indexOf_shift, hit, Option.map_some]
  change JSNumber.fromBig (_ + (JSNumber.fromBig i).asInt) =
    JSNumber.fromBig ((Offset.absolute x.length k + i : Nat) : Int)
  rw [JSNumber.asInt_fromBig i (Nat.le_of_lt small), Int.natCast_add]

end JSText

namespace Term
open JSText

@[simp] def textIncludes (input needle : Term Units) (start : Term Offset) : Term Bool :=
  arraySearch input needle start fun x p k => (JSText.indexOf x p k).isSome

@[simp] def textIndexOf (input needle : Term Units) (start : Term Offset) : Term JSNumber :=
  arraySearch input needle start fun x p k => Locate.indexNumber (JSText.indexOf x p k)

theorem textIncludes_ok (input needle : Term Units) (start : Term Offset) (result : Bool) :
    (textIncludes input needle start).execute = .ok result ↔
      ∃ x p k, input.execute = .ok x ∧ needle.execute = .ok p ∧ start.execute = .ok k ∧
        (result = true ↔ ∃ i, Offset.absolute x.length k ≤ i ∧ occursAt x p i) := by
  rw [textIncludes, execute_arraySearch]
  cases input.execute <;> cases needle.execute <;> cases start.execute <;>
    simp [Except.bind, Except.map, ← indexOf_exists]
  exact eq_comm

theorem textIndexOf_ok (input needle : Term Units) (start : Term Offset) (result : JSNumber) :
    (textIndexOf input needle start).execute = .ok result ↔
      ∃ x p k, input.execute = .ok x ∧ needle.execute = .ok p ∧ start.execute = .ok k ∧
        SearchResult x p k result := by
  rw [textIndexOf, execute_arraySearch]
  cases input.execute <;> cases needle.execute <;> cases start.execute <;>
    simp [Except.bind, Except.map, indexOf_result]

end Term
