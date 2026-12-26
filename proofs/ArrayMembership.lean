import Locate
import Membership
import Slice
import Execution

/- Array.includes and Array.indexOf use the same clamped starting position.
   The result of indexOf is measured from the beginning of the original
   array even when searching only a suffix. -/
namespace Locate
variable {α : Type}

def fromOffset (p : α → Bool) (xs : List α) (k : Offset) : Option Nat :=
  let start := Offset.clamp xs.length k
  ((xs.drop start).findIdx? p).map (start + ·)

theorem suffix_slice (xs : List α) (k : Offset) :
    Offset.slice xs k .above = xs.drop (Offset.clamp xs.length k) := by
  simp [Offset.slice]

theorem fromOffset_first (p : α → Bool) (xs : List α) (k : Offset) (i : Nat) :
    fromOffset p xs k = some i ↔
      ∃ hi : i < xs.length, Offset.clamp xs.length k ≤ i ∧ p xs[i] = true ∧
        ∀ j, Offset.clamp xs.length k ≤ j → ∀ hj : j < i,
          p (xs[j]'(Nat.lt_trans hj hi)) = false := by
  let start := Offset.clamp xs.length k
  change ((xs.drop start).findIdx? p).map (start + ·) = some i ↔ _
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨index, hit, rfl⟩
    obtain ⟨bound, yes, earlier⟩ := List.findIdx?_eq_some_iff_getElem.mp hit
    have hi : start + index < xs.length := by simp at bound; omega
    refine ⟨hi, Nat.le_add_right _ _, by simpa only [List.getElem_drop] using yes, ?_⟩
    intro j hj lt
    change start ≤ j at hj
    have h := earlier (j - start) (by omega)
    simpa [List.getElem_drop, Nat.add_sub_of_le hj] using h
  · rintro ⟨hi, ge, yes, earlier⟩
    change start ≤ i at ge
    refine ⟨i - start, List.findIdx?_eq_some_iff_getElem.mpr ⟨by simp; omega, ?_, ?_⟩,
      Nat.add_sub_of_le ge⟩
    · simpa [List.getElem_drop, Nat.add_sub_of_le ge] using yes
    · intro j hj
      have h := earlier (start + j) (Nat.le_add_right ..) (by omega)
      simpa [List.getElem_drop] using h

theorem fromOffset_none (p : α → Bool) (xs : List α) (k : Offset) :
    fromOffset p xs k = none ↔
      ∀ j, Offset.clamp xs.length k ≤ j → ∀ hj : j < xs.length, p xs[j] = false := by
  let start := Offset.clamp xs.length k
  change ((xs.drop start).findIdx? p).map (start + ·) = none ↔ _
  rw [Option.map_eq_none_iff, List.findIdx?_eq_none_iff]
  constructor
  · intro h j ge hj
    change start ≤ j at ge
    have inRange : j - start < (xs.drop start).length := by simp; omega
    have no := h _ (List.getElem_mem inRange)
    simpa [List.getElem_drop, Nat.add_sub_of_le ge] using no
  · intro h x mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    simp only [List.getElem_drop]
    exact h (start + j) (Nat.le_add_right ..) (by simp at hj; omega)

@[simp] theorem fromOffset_exists (p : α → Bool) (xs : List α) (k : Offset) :
    (fromOffset p xs k).isSome = (Offset.slice xs k .above).any p := by
  simp [fromOffset, suffix_slice]

@[simp] theorem findIdx_false (xs : List α) :
    xs.findIdx? (fun _ => false) = none :=
  List.findIdx?_eq_none_iff.mpr (by simp)

@[simp] theorem fromOffset_false (xs : List α) (k : Offset) :
    fromOffset (fun _ => false) xs k = none := by simp [fromOffset]

@[simp] theorem fromOffset_zero (p : α → Bool) (xs : List α) :
    fromOffset p xs (.integer 0) = xs.findIdx? p := by simp [fromOffset]

@[simp] theorem fromOffset_below (p : α → Bool) (xs : List α) :
    fromOffset p xs .below = xs.findIdx? p := by simp [fromOffset, Offset.clamp]

@[simp] theorem fromOffset_above (p : α → Bool) (xs : List α) :
    fromOffset p xs .above = none := by simp [fromOffset]

@[simp] theorem fromOffset_nil (p : α → Bool) (k : Offset) :
    fromOffset p [] k = none := by simp [fromOffset]

theorem fromOffset_exact (p : α → Bool) (xs : List α) (k : Offset)
    (valid : xs.length < NativeArray.limit) :
    (indexNumber (fromOffset p xs k)).toBig? =
      some (((fromOffset p xs k).map Int.ofNat).getD (-1)) := by
  apply index_exact
  intro i hi
  have hit : i < xs.length := ((fromOffset_first p xs k i).mp hi).choose
  unfold NativeArray.limit at valid
  omega

-- Search the original array with an independent position predicate.
-- This characterizes the least eligible index even with duplicate values.
theorem fromOffset_zip (p : α → Bool) (xs : List α) (k : Offset) :
    xs.zipIdx.findIdx? (fun e => decide (Offset.clamp xs.length k ≤ e.2) && p e.1) =
      fromOffset p xs k := by
  apply Option.ext
  intro i
  rw [List.findIdx?_eq_some_iff_getElem, fromOffset_first]
  simp only [List.getElem_zipIdx, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hi, ⟨ge, yes⟩, earlier⟩
    refine ⟨by simpa using hi, ge, yes, ?_⟩
    intro j afterStart beforeHit
    exact Bool.eq_false_iff.mpr (fun h => earlier j beforeHit ⟨afterStart, h⟩)
  · rintro ⟨hi, ge, yes, earlier⟩
    refine ⟨by simpa using hi, ⟨ge, yes⟩, ?_⟩
    rintro j beforeHit ⟨afterStart, h⟩
    rw [earlier j afterStart beforeHit] at h
    contradiction

@[simp] theorem skipped (length : Nat) (k : Offset) :
    (length : Int) - ((length - Offset.clamp length k : Nat) : Int) = (Offset.clamp length k : Int) := by
  have bound := Offset.clamp_le length k
  omega

theorem zip_plain (p : α → Bool) (xs : List α) :
    xs.zipIdx.findIdx? (fun e => p e.1) = xs.findIdx? p := by
  exact (List.findIdx?_map (p := p) (f := Prod.fst) (l := xs.zipIdx)).symm.trans
    (congrArg (List.findIdx? p) (List.zipIdx_map_fst 0 xs))

@[simp] theorem zip_beq [BEq α] (xs : List α) (key : α) :
    xs.zipIdx.findIdx? (fun e => e.1 == key) = xs.findIdx? (fun x => x == key) :=
  zip_plain (fun x => x == key) xs

@[simp] theorem zip_strict (xs : List JSNumber) (key : JSNum) :
    xs.zipIdx.findIdx? (fun e => e.1.raw.eq key) = xs.findIdx? (fun x => x.raw.eq key) :=
  zip_plain (fun x => x.raw.eq key) xs

@[simp] theorem fromOffset_beq [BEq α] (xs : List α) (key : α) (k : Offset) :
    xs.zipIdx.findIdx? (fun e => decide (Offset.clamp xs.length k ≤ e.2) && e.1 == key) =
      fromOffset (fun x => x == key) xs k :=
  fromOffset_zip (fun x => x == key) xs k

@[simp] theorem fromOffset_strict (xs : List JSNumber) (key : JSNum) (k : Offset) :
    xs.zipIdx.findIdx? (fun e => decide (Offset.clamp xs.length k ≤ e.2) && e.1.raw.eq key) =
      fromOffset (fun x => x.raw.eq key) xs k :=
  fromOffset_zip (fun x => x.raw.eq key) xs k

theorem fromOffset_position (p : α → Bool) (xs : List α) (k : Offset) (i : Nat)
    (valid : xs.length < NativeArray.limit) :
    (indexNumber (fromOffset p xs k)).toBig? = some (Int.ofNat i) ↔
      ∃ hi : i < xs.length, Offset.clamp xs.length k ≤ i ∧ p xs[i] = true ∧
        ∀ j, Offset.clamp xs.length k ≤ j → ∀ hj : j < i,
          p (xs[j]'(Nat.lt_trans hj hi)) = false := by
  rw [fromOffset_exact _ _ _ valid, ← fromOffset_first]
  cases fromOffset p xs k <;> simp <;> omega

theorem fromOffset_sentinel (p : α → Bool) (xs : List α) (k : Offset) :
    indexNumber (fromOffset p xs k) = .ord (-0x3ff0000000000000) ↔
      ∀ j, Offset.clamp xs.length k ≤ j → ∀ hj : j < xs.length, p xs[j] = false := by
  rw [← fromOffset_none]
  cases h : fromOffset p xs k with
  | none => exact iff_of_true rfl rfl
  | some i =>
    have h := index_nonneg (some i)
    constructor
    · intro eq
      rw [eq] at h
      contradiction
    · intro eq
      contradiction

end Locate

namespace JSNumber

theorem includes_from_iff (xs : List JSNumber) (value : JSNumber) (k : Offset) :
    includes (Offset.slice xs k .above) value = true ↔
      ∃ i, Offset.clamp xs.length k ≤ i ∧ ∃ hi : i < xs.length, xs[i].raw = value.raw := by
  rw [includes, ← Locate.fromOffset_exists, Option.isSome_iff_ne_none, Ne, Locate.fromOffset_none]
  simp [sameZero_iff]

theorem strict_presence (xs : List JSNumber) (value : JSNumber) (k : Offset) :
    (Locate.fromOffset (fun x => x.eq value) xs k).isSome =
      (!value.isNaN && includes (Offset.slice xs k .above) value) := by
  cases value <;> simp

theorem strict_nan (xs : List JSNumber) (k : Offset) :
    Locate.indexNumber (Locate.fromOffset (fun x => x.eq nan) xs k) =
      .ord (-0x3ff0000000000000) := by
  simp [Locate.indexNumber]

theorem strict_signed_zero (xs : List JSNumber) (k : Offset) :
    Locate.fromOffset (fun x => x.eq negZero) xs k =
      Locate.fromOffset (fun x => x.eq (ord 0)) xs k := rfl

end JSNumber

namespace Term
variable {α β γ : Type}

/- The receiver, the needle and fromIndex are evaluated in that order
   even if the receiver turns out to be an empty array. -/
def arraySearch (input : Term (List α)) (needle : Term γ) (start : Term Offset)
    (query : List α → γ → Offset → β) :=
  bind input fun xs => binary needle start (query xs)

@[simp] theorem arraySearch_out (input : Term (List α)) (needle : Term γ) (start : Term Offset)
    (query : List α → γ → Offset → β) :
    (arraySearch input needle start query).out =
      Outcome.bind input.out fun xs => Outcome.binary needle.out start.out (query xs) := rfl

theorem execute_arraySearch (input : Term (List α)) (needle : Term γ) (start : Term Offset)
    (query : List α → γ → Offset → β) :
    (arraySearch input needle start query).execute =
      input.execute.bind fun xs => needle.execute.bind fun value =>
        start.execute.map (query xs value) := by
  simp only [arraySearch, execute_bind, execute_binary]

theorem arraySearch_error (input : Term (List α)) (needle : Term γ) (start : Term Offset)
    (query : List α → γ → Offset → β) (f : Fault) :
    (arraySearch input needle start query).execute = .error f ↔
      input.execute = .error f ∨
      ∃ xs, input.execute = .ok xs ∧ (needle.execute = .error f ∨
        ∃ value, needle.execute = .ok value ∧ start.execute = .error f) := by
  rw [execute_arraySearch]
  cases input.execute with
  | error => simp [Except.bind]
  | ok =>
    cases needle.execute with
    | error => simp [Except.bind]
    | ok => cases start.execute <;> simp [Except.bind, Except.map]

@[simp] def includesFrom (includes : List α → α → Bool) (input : Term (List α))
    (needle : Term α) (start : Term Offset) : Term Bool :=
  arraySearch input needle start fun xs value k => includes (Offset.slice xs k .above) value

@[simp] def indexOfFrom (strict : α → α → Bool) (input : Term (List α))
    (needle : Term α) (start : Term Offset) : Term JSNumber :=
  arraySearch input needle start fun xs value k =>
    Locate.indexNumber (Locate.fromOffset (fun x => strict x value) xs k)

end Term
