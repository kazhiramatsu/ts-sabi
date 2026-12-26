import TextSearch
set_option exponentiation.threshold 4096

/- ECMA-262 22.1.3.11. An omitted position and undefined convert to NaN.
   Only this search treats NaN as an unbounded upper limit. The position
   bounds the start of the match, even if its end lies to the right. -/
namespace JSNumber

def lastOffset (x : JSNumber) : Offset :=
  if x.isNaN then .above else x.offset

@[simp] theorem lastOffset_nan : nan.lastOffset = .above := rfl

@[simp] theorem lastOffset_ord (r : Int) : (ord r).lastOffset = (ord r).offset := rfl

@[simp] theorem lastOffset_negZero : negZero.lastOffset = .integer 0 := rfl

@[simp] theorem lastOffset_prev : (ord 0x3ff0000000000000).neg.lastOffset = .integer (-1) :=
  offset_prev

theorem lastOffset_infinite (neg : Bool) :
    (ord (JSNum.signed neg Rounding.infinity)).lastOffset =
      if neg then .below else .above := offset_infinite neg

theorem lastOffset_finite (x : JSNumber) {r : Int} (hr : x.raw = .ord r)
    (lt : r.natAbs < Rounding.infinity) (z : Int) :
    x.lastOffset = .integer z ↔
      Integral.Within .trunc (JSNum.unscale r) (z * JSNum.scale) JSNum.scale := by
  have ok : x.isNaN = false := by simp [hr]
  rw [lastOffset, ok, ite_eq_right (by decide)]
  exact offset_finite x hr lt z

end JSNumber

namespace JSText

-- Search from a known possible start towards zero, in UTF-16 code units.
def scanBack (x p : Units) : Nat → Option Nat
  | 0 => if startsWith x p then some 0 else none
  | n + 1 => if startsWith (x.drop (n + 1)) p then some (n + 1) else scanBack x p n

theorem scanBack_last (x p : Units) (n i : Nat) (bound : n ≤ x.length) :
    scanBack x p n = some i ↔ i ≤ n ∧ occursAt x p i ∧
      ∀ j, i < j → j ≤ n → ¬occursAt x p j := by
  induction n with
  | zero =>
    cases i <;> cases h : startsWith x p <;> simp [scanBack, occurs_iff, h] <;> omega
  | succ n ih =>
    have here : occursAt x p (n+1) ↔ startsWith (x.drop (n+1)) p = true :=
      (occurs_iff ..).trans (and_iff_right bound)
    rw [scanBack]
    split
    next found =>
      rw [Option.some.injEq]
      have hit := here.mpr found
      constructor
      · rintro rfl
        exact ⟨Nat.le_refl _, hit, fun _ _ _ => by omega⟩
      · rintro ⟨le, _, last⟩
        exact Nat.le_antisymm (Nat.le_of_not_gt fun h => last _ h (Nat.le_refl _) hit) le
    next missed =>
      rw [ih (by omega)]
      constructor
      · rintro ⟨le, hit, last⟩
        refine ⟨by omega, hit, ?_⟩
        intro j hj jb other
        by_cases eq : j = n+1
        · subst j; exact missed (here.mp other)
        · exact last _ hj (by omega) other
      · rintro ⟨le, hit, last⟩
        have ne : i ≠ n+1 := fun h => missed (here.mp (h ▸ hit))
        exact ⟨by omega, hit, fun j hj jb => last j hj (by omega)⟩

theorem scanBack_none (x p : Units) (n : Nat) (bound : n ≤ x.length) :
    scanBack x p n = none ↔ ∀ j, j ≤ n → ¬occursAt x p j := by
  induction n with
  | zero => cases h : startsWith x p <;> simp [scanBack, occurs_iff, h]
  | succ n ih =>
    rw [scanBack]
    have here : occursAt x p (n+1) ↔ startsWith (x.drop (n+1)) p = true :=
      (occurs_iff ..).trans (and_iff_right bound)
    split
    next found => exact iff_of_false (by simp) fun h => h (n+1) (Nat.le_refl _) (here.mpr found)
    next missed =>
      rw [ih (by omega)]
      constructor
      · intro h j hj other
        by_cases eq : j = n+1
        · subst j; exact missed (here.mp other)
        · exact h j (by omega) other
      · exact fun h j hj => h j (by omega)

def lastIndexOf (x p : Units) (k : Offset) : Option Nat :=
  if p.length ≤ x.length then scanBack x p (Offset.absolute (x.length - p.length) k)
  else none

private theorem max_start {x p : Units} {i : Nat} (k : Offset) (hit : occursAt x p i) :
    i ≤ Offset.absolute (x.length - p.length) k ↔ i ≤ Offset.absolute x.length k := by
  have bound := occurs_bound hit
  cases k <;> simp only [Offset.absolute] <;> omega

theorem lastIndexOf_last (x p : Units) (k : Offset) (i : Nat) :
    lastIndexOf x p k = some i ↔ i ≤ Offset.absolute x.length k ∧ occursAt x p i ∧
      ∀ j, i < j → j ≤ Offset.absolute x.length k → ¬occursAt x p j := by
  have bound := Offset.absolute_le (x.length - p.length) k
  rw [lastIndexOf]
  split
  · rw [scanBack_last _ _ _ _ (by omega)]
    constructor
    · rintro ⟨le, hit, last⟩
      exact ⟨(max_start k hit).mp le, hit,
        fun j hj jb h => last j hj ((max_start k h).mpr jb) h⟩
    · rintro ⟨le, hit, last⟩
      exact ⟨(max_start k hit).mpr le, hit,
        fun j hj jb h => last j hj ((max_start k h).mp jb) h⟩
  · exact iff_of_false (by simp) (fun h => by have := occurs_bound h.2.1; omega)

theorem lastIndexOf_none (x p : Units) (k : Offset) :
    lastIndexOf x p k = none ↔ ∀ j, j ≤ Offset.absolute x.length k → ¬occursAt x p j := by
  have bound := Offset.absolute_le (x.length - p.length) k
  rw [lastIndexOf]
  split
  · rw [scanBack_none _ _ _ (by omega)]
    exact ⟨fun h j jb hit => h j ((max_start k hit).mpr jb) hit,
      fun h j jb hit => h j ((max_start k hit).mp jb) hit⟩
  · exact iff_of_true rfl fun _ _ h => by have := occurs_bound h; omega

theorem lastIndexOf_exists (x p : Units) (k : Offset) :
    (lastIndexOf x p k).isSome = true ↔
      ∃ j, j ≤ Offset.absolute x.length k ∧ occursAt x p j := by
  simpa [Option.isSome_iff_ne_none] using not_congr (lastIndexOf_none x p k)

theorem lastIndexOf_bound (x p : Units) (k : Offset) (i : Nat)
    (hit : lastIndexOf x p k = some i) (valid : Valid x) : i < 2 ^ 53 :=
  Nat.lt_of_le_of_lt (Nat.le_trans ((lastIndexOf_last ..).mp hit).1
    (Offset.absolute_le ..)) valid

theorem lastIndexOf_exact (x p : Units) (k : Offset) (valid : Valid x) :
    (Locate.indexNumber (lastIndexOf x p k)).toBig? =
      some (((lastIndexOf x p k).map Int.ofNat).getD (-1)) :=
  Locate.index_exact _ (fun i hit => lastIndexOf_bound _ _ _ i hit valid)

theorem lastIndexOf_position (x p : Units) (k : Offset) (i : Nat) (valid : Valid x) :
    (Locate.indexNumber (lastIndexOf x p k)).toBig? = some (Int.ofNat i) ↔
      i ≤ Offset.absolute x.length k ∧ occursAt x p i ∧
        ∀ j, i < j → j ≤ Offset.absolute x.length k → ¬occursAt x p j := by
  rw [lastIndexOf_exact _ _ _ valid, ← lastIndexOf_last]
  cases lastIndexOf x p k <;> simp <;> omega

theorem lastIndexOf_sentinel (x p : Units) (k : Offset) :
    Locate.indexNumber (lastIndexOf x p k) = .ord (-0x3ff0000000000000) ↔
      ∀ j, j ≤ Offset.absolute x.length k → ¬occursAt x p j := by
  rw [← lastIndexOf_none]
  cases lastIndexOf x p k with
  | none => exact iff_of_true rfl rfl
  | some i =>
    have h := Locate.index_nonneg (some i)
    constructor
    · intro eq
      rw [eq] at h
      contradiction
    · intro eq
      contradiction

def LastSearchResult (x p : Units) (k : Offset) (result : JSNumber) : Prop :=
  (result = .ord (-0x3ff0000000000000) ∧
    ∀ j, j ≤ Offset.absolute x.length k → ¬occursAt x p j) ∨
  ∃ i, result = .fromBig (Int.ofNat i) ∧ i ≤ Offset.absolute x.length k ∧
    occursAt x p i ∧ ∀ j, i < j → j ≤ Offset.absolute x.length k → ¬occursAt x p j

theorem lastIndexOf_result (x p : Units) (k : Offset) (result : JSNumber) :
    Locate.indexNumber (lastIndexOf x p k) = result ↔ LastSearchResult x p k result := by
  simp only [LastSearchResult, ← lastIndexOf_none, ← lastIndexOf_last]
  cases lastIndexOf x p k <;> simp [Locate.indexNumber, eq_comm]

@[simp] theorem lastIndexOf_present (x p : Units) :
    (lastIndexOf x p .above).isSome = includes x p := by
  apply Bool.eq_iff_iff.mpr
  rw [lastIndexOf_exists, includes_iff]
  constructor
  · rintro ⟨_, _, left, right, _, eq⟩
    exact ⟨left, right, eq⟩
  · rintro ⟨left, right, eq⟩
    exact ⟨left.length, by rw [Offset.absolute_above, ← eq]; simp, left, right, rfl, eq⟩

@[simp] theorem lastIndexOf_empty (x : Units) (k : Offset) :
    lastIndexOf x [] k = some (Offset.absolute x.length k) := by
  have le := Offset.absolute_le x.length k
  rw [lastIndexOf_last]
  exact ⟨Nat.le_refl _, (occurs_iff ..).mpr ⟨le, (starts_iff ..).mpr ⟨_, rfl⟩⟩,
    fun _ _ _ => by omega⟩

-- A reverse search succeeds precisely when its upper limit reaches
-- the *first* occurrence computed by the forward search.
theorem lastIndexOf_by_first (x p : Units) (k : Offset) (i : Nat)
    (first : scan p x = some i) :
    (lastIndexOf x p k).isSome = true ↔ i ≤ Offset.absolute x.length k := by
  obtain ⟨here, earliest⟩ := (scan_first ..).mp first
  rw [lastIndexOf_exists]
  constructor
  · rintro ⟨j, le, hit⟩
    exact Nat.le_trans (Nat.le_of_not_gt fun h => earliest j h hit) le
  · exact fun le => ⟨i, le, here⟩

@[simp] theorem lastIndexOf_absent (x p : Units) (k : Offset) (absent : includes x p = false) :
    lastIndexOf x p k = none := by
  rw [lastIndexOf_none]
  rintro j _ ⟨left, right, _, h⟩
  have := (includes_iff ..).mpr ⟨left, right, h⟩
  rw [absent] at this
  contradiction

@[simp] theorem lastIndexOf_first_le (x p : Units) (k : Offset) (valid : x.length < limit)
    (found : includes x p = true) :
    (lastIndexOf x p k).isSome = decide ((Locate.indexNumber (scan p x)).asInt ≤
      (Offset.absolute x.length k : Int)) := by
  obtain ⟨i, hit⟩ := Option.isSome_iff_exists.mp ((scan_present _ _).trans found)
  apply Bool.eq_iff_iff.mpr
  rw [lastIndexOf_by_first x p k i hit, hit, decide_eq_true_eq]
  change _ ↔ (JSNumber.fromBig i).asInt ≤ _
  rw [JSNumber.asInt_fromBig i (Nat.le_of_lt (scan_bound _ _ _ hit valid)), Int.ofNat_le]

theorem lastIndexOf_too_long (x p : Units) (k : Offset) (long : x.length < p.length) :
    lastIndexOf x p k = none := by simp [lastIndexOf, Nat.not_le_of_gt long]

theorem lastIndexOf_zero (x p : Units) :
    lastIndexOf x p (.integer 0) = if startsWith x p then some 0 else none := by
  cases h : startsWith x p with
  | true =>
    simp only [ite_true, lastIndexOf_last, Offset.absolute_zero]
    exact ⟨Nat.le_refl _, (occurs_iff ..).mpr ⟨Nat.zero_le _, by simpa using h⟩,
      fun _ _ _ => by omega⟩
  | false => simp [lastIndexOf_none, occurs_iff, h]

@[simp] theorem lastIndexOf_negative (x p : Units) (z : Int) (h : z < 0) :
    lastIndexOf x p (.integer z) = if startsWith x p then some 0 else none := by
  rw [← lastIndexOf_zero]
  simp only [lastIndexOf, (Offset.clamp_negative _ z h).2, Offset.absolute_zero]

@[simp] theorem lastIndexOf_below (x p : Units) :
    lastIndexOf x p .below = if startsWith x p then some 0 else none := by
  rw [← lastIndexOf_zero]
  simp only [lastIndexOf, Offset.absolute_zero]
  rfl

theorem lastIndexOf_infinite (x p : Units) (neg : Bool) :
    lastIndexOf x p (JSNumber.ord (JSNum.signed neg Rounding.infinity)).lastOffset =
      if neg then (if startsWith x p then some 0 else none) else lastIndexOf x p .above := by
  rw [JSNumber.lastOffset_infinite]
  cases neg <;> simp

theorem lastIndexOf_signed_zero (x p : Units) :
    lastIndexOf x p JSNumber.negZero.lastOffset =
      lastIndexOf x p (JSNumber.ord 0).lastOffset := by simp

@[simp] theorem lastIndexOf_self (x : Units) (k : Offset) :
    lastIndexOf x x k = some 0 := by
  rw [lastIndexOf_last]
  refine ⟨Nat.zero_le _, ⟨[], [], rfl, by simp⟩, ?_⟩
  intro j hj _ hit
  have := occurs_bound hit
  omega

@[simp] theorem lastIndexOf_suffix (x p : Units) :
    lastIndexOf (x ++ p) p .above = some x.length := by
  rw [lastIndexOf_last]
  refine ⟨by simp, ⟨x, [], rfl, by simp⟩, ?_⟩
  intro j hj _ hit
  have := occurs_bound hit
  rw [List.length_append] at this
  omega

end JSText

namespace Term
open JSText

@[simp] def textLastIndexOf (input needle : Term Units) (start : Term Offset) : Term JSNumber :=
  arraySearch input needle start fun x p k => Locate.indexNumber (JSText.lastIndexOf x p k)

theorem textLastIndexOf_ok (input needle : Term Units) (start : Term Offset) (result : JSNumber) :
    (textLastIndexOf input needle start).execute = .ok result ↔
      ∃ x p k, input.execute = .ok x ∧ needle.execute = .ok p ∧ start.execute = .ok k ∧
        LastSearchResult x p k result := by
  rw [textLastIndexOf, execute_arraySearch]
  cases input.execute <;> cases needle.execute <;> cases start.execute <;>
    simp [Except.bind, Except.map, lastIndexOf_result]

end Term
