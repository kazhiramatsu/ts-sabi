import Integral
set_option exponentiation.threshold 4096

/- Relative indexing and slicing use ToIntegerOrInfinity. This conversion
   differs from property indexing and from converting a number to bigint. -/
inductive Offset where
  | below
  | integer (z : Int)
  | above
  deriving DecidableEq, Inhabited

namespace JSNumber
open Rounding JSNum

def offset (x : JSNumber) : Offset :=
  if x.isNaN then .integer 0
  else if x.isFinite then .integer x.asInt
  else if x.negative then .below else .above

theorem trunc_asInt (x : JSNumber) {r : Int} (hr : x.raw = .ord r) :
    x.asInt = Integral.target .trunc r := by
  simp [asInt, hr, Integral.target, Integral.magnitude, Integral.bump]

theorem offset_finite (x : JSNumber) {r : Int} (hr : x.raw = .ord r) (lt : r.natAbs < infinity)
    (z : Int) : x.offset = .integer z ↔
      Integral.Within .trunc (unscale r) (z * scale) scale := by
  rw [← Integral.target_iff, ← trunc_asInt x hr]
  simp [offset, hr, lt]

theorem offset_integer (x : JSNumber) {z : Int} (h : x.ExactInteger z) :
    x.offset = .integer z := by
  obtain ⟨r, hr, lt, he⟩ := h
  rw [offset_finite x hr lt, ← Integral.target_iff]
  exact Integral.target_of_exact _ he

@[simp] theorem offset_nan : nan.offset = .integer 0 := rfl
@[simp] theorem offset_zero : (ord 0).offset = .integer 0 := rfl
@[simp] theorem offset_negzero : negZero.offset = .integer 0 := rfl

theorem offset_infinite (s : Bool) : (ord (signed s infinity)).offset =
    if s then .below else .above := by cases s <;> decide +kernel

theorem offset_position (x : JSNumber) (k : Nat) (h : x.Position k) :
    x.offset = .integer k := by
  obtain ⟨r, hr, ge, lt, he⟩ := h
  apply offset_integer
  refine ⟨r, hr, lt, ?_⟩
  simp [unscale, signed, he, Int.not_lt.mpr ge]

end JSNumber

namespace Offset
variable {α : Type}

def relative (length : Nat) (z : Int) : Int :=
  if z < 0 then (length : Int) + z else z

def at? (xs : List α) : Offset → Option α
  | .integer z =>
    let i := relative xs.length z
    if 0 ≤ i then xs[i.toNat]? else none
  | .below | .above => none

theorem at_iff (xs : List α) (k : Offset) (a : α) :
    at? xs k = some a ↔ ∃ i : Nat, xs[i]? = some a ∧
      (k = .integer i ∨ k = .integer ((i : Int) - xs.length)) := by
  cases k with
  | below | above => simp [at?]
  | integer z =>
    simp only [at?, integer.injEq]
    constructor
    · split
      next h =>
        intro hit
        refine ⟨_, hit, ?_⟩
        unfold relative at *
        split at * <;> omega
      next => simp
    · rintro ⟨i, hit, he⟩
      have lt := (List.getElem?_eq_some_iff.mp hit).choose
      have eq : relative xs.length z = (i : Int) := by
        unfold relative; split <;> omega
      rw [eq, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast, hit]

end Offset

namespace Offset
variable {α : Type}

theorem misses (xs : List α) (z : Int) :
    at? xs (.integer z) = none ↔ z < -(xs.length : Int) ∨ (xs.length : Int) ≤ z := by
  simp only [at?, relative]
  split <;> simp <;> omega

@[simp] theorem at_nat (xs : List α) (n : Nat) : at? xs (.integer n) = xs[n]? := by
  simp [at?, relative, Int.not_lt.mpr (Int.natCast_nonneg n)]

@[simp] theorem at_zero (xs : List α) : at? xs (.integer 0) = xs[0]? := at_nat xs 0

@[simp] theorem at_last (xs : List α) :
    at? xs (.integer (-1)) = xs[xs.length - 1]? := by
  by_cases h : 0 < xs.length
  · have he : ((xs.length : Int) + (-1)).toNat = xs.length - 1 := by omega
    simp [at?, relative, he]; omega
  · simp [List.eq_nil_of_length_eq_zero (by omega : xs.length = 0), at?, relative]

end Offset

namespace Offset
variable {α : Type}

theorem in_bounds [Inhabited α] (xs : List α) (i : JSNumber) (h : i.inBounds xs.length = true) :
    at? xs i.offset = some (xs[i.ordinal]?.getD default) := by
  obtain ⟨k, hp, lt⟩ := (i.bounds_iff xs.length).mp h
  have hi := (i.position_iff k).mpr hp
  rw [i.offset_position k hp, at_nat, i.index_value hi]
  simp [lt]

theorem lookup_agrees [Inhabited α] (xs : List α) (i : JSNumber) (v : α)
    (h : (Outcome.lookup xs i).run = some v) : at? xs i.offset = some v := by
  obtain ⟨k, hp, hv⟩ := (Outcome.lookup_success ..).mp h
  rw [i.offset_position k hp, at_nat, hv]

end Offset

namespace JSNumber

theorem offset_literal (n code : Nat) (h : JSNum.Represents n code) :
    (literal n code h).offset = .integer n := by
  exact offset_position _ n ⟨_, rfl, Int.natCast_nonneg code, h.1, h.2⟩

theorem offset_neg_literal (n code : Nat) (h : JSNum.Represents n code) :
    (literal n code h).neg.offset = .integer (-n : Int) := by
  apply offset_integer
  refine ⟨-(code : Int), by simp, by simpa using h.1, ?_⟩
  rw [JSNum.unscale_neg, Int.neg_mul]
  simp [JSNum.unscale, JSNum.signed, Int.not_lt.mpr (Int.natCast_nonneg code), h.2, JSNum.scale]

@[simp] theorem offset_prev : (ord 0x3ff0000000000000).neg.offset = .integer (-1) :=
  offset_neg_literal 1 0x3ff0000000000000 (by unfold JSNum.Represents; decide +kernel)

@[simp] theorem offset_next : (ord 0x3ff0000000000000).offset = .integer 1 :=
  offset_literal 1 0x3ff0000000000000 (by unfold JSNum.Represents; decide +kernel)

end JSNumber

namespace Offset

@[grind =>] theorem ordinal_in_bounds (r : Int) (n : Nat)
    (hi : (JSNumber.ord r).isInteger = true) (ge : 0 ≤ r)
    (before : (JSNumber.ord r).before n = true) :
    (JSNumber.ord r).ordinal < n := by
  have h : (JSNumber.ord r).inBounds n = true := by simp [hi, ge, before]
  obtain ⟨k, hp, lt⟩ := (JSNumber.bounds_iff ..).mp h
  rwa [JSNumber.index_value _ ((JSNumber.position_iff ..).mpr hp)]

@[grind =] theorem at_ord_in_bounds {α : Type} (xs : List α) (r : Int)
    (hi : (JSNumber.ord r).isInteger = true) (ge : 0 ≤ r)
    (before : (JSNumber.ord r).before xs.length = true) :
    at? xs (JSNumber.ord r).offset = xs[(JSNumber.ord r).ordinal]? := by
  have h : (JSNumber.ord r).inBounds xs.length = true := by simp [hi, ge, before]
  obtain ⟨k, hp, _⟩ := (JSNumber.bounds_iff ..).mp h
  rw [JSNumber.offset_position _ _ hp, at_nat, JSNumber.index_value _ ((JSNumber.position_iff ..).mpr hp)]

@[grind =] theorem at_infinite {α : Type} (xs : List α) (r : Int)
    (h : Rounding.infinity ≤ r.natAbs) :
    at? xs (JSNumber.ord r).offset = none := by
  simp [JSNumber.offset, Nat.not_lt.mpr h]
  split <;> rfl

end Offset

@[simp] theorem JSNumber.ordinal_negZero : negZero.ordinal = 0 := rfl

@[simp] theorem JSNumber.before_negZero (n : Nat) : negZero.before n = decide (0 < n) := by
  simp [before, Rounding.infinity]
