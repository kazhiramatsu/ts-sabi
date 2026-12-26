import Translation
import Quotient

namespace JSNumber
open Rounding JSNum

-- Array positions must be nonnegative finite integers. Both zeros
-- designate the same position. Fractional and infinite keys do not.
def Position (x : JSNumber) (k : Nat) : Prop :=
  ∃ r : Int, x.raw = .ord r ∧ 0 ≤ r ∧ r.natAbs < infinity ∧ units r.natAbs = k * scale

def ordinal (x : JSNumber) : Nat :=
  match x.raw with
  | .nan => 0
  | .ord r => units r.natAbs / scale

def isInteger (x : JSNumber) : Bool :=
  match x.raw with
  | .nan => false
  | .ord r => decide (r.natAbs < infinity ∧ units r.natAbs % scale = 0)

@[simp] theorem integer_nan : isInteger nan = false := rfl
@[simp] theorem integer_negZero : isInteger negZero = true := by decide +kernel

def index? (x : JSNumber) : Option Nat :=
  if x.isInteger && (JSNumber.ord 0).le x then some x.ordinal else none

def before (x : JSNumber) (length : Nat) : Bool :=
  match x.raw with
  | .nan => false
  | .ord r => decide (r < 0 ∨ (r.natAbs < infinity ∧ x.ordinal < length))

def inBounds (x : JSNumber) (length : Nat) : Bool :=
  x.isInteger && (JSNumber.ord 0).le x && x.before length

def equalLength (x : JSNumber) (length : Nat) : Bool :=
  x.isInteger && (JSNumber.ord 0).le x && x.ordinal == length

theorem position_iff (x : JSNumber) (k : Nat) : x.index? = some k ↔ x.Position k := by
  unfold index? isInteger JSNumber.le ordinal Position
  cases x.raw with
  | nan => simp
  | ord r =>
    simp only [raw_ord, JSNum.le_ord, Bool.and_eq_true, decide_eq_true_eq,
      JSNum.ord.injEq]
    split
    next h =>
      obtain ⟨⟨hf, hm⟩, hr⟩ := h
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨r, rfl, hr, hf, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)).symm⟩
      · rintro ⟨_, rfl, _, _, he⟩
        rw [he, Nat.mul_div_cancel _ scale_pos]
    next h =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨_, rfl, hr, hf, he⟩
      apply h
      exact ⟨⟨hf, by rw [he, Nat.mul_mod_left]⟩, hr⟩

theorem equal_length_iff (x : JSNumber) (n : Nat) :
    x.equalLength n = true ↔ x.Position n := by
  rw [← position_iff]
  unfold index? equalLength
  split <;> simp_all

theorem before_iff (x : JSNumber) (n : Nat) :
    x.before n = true ↔
      ∃ r : Int, x.raw = .ord r ∧ (r < 0 ∨ r.natAbs < infinity ∧ units r.natAbs < n * scale) := by
  unfold before ordinal
  cases x.raw with
  | nan => simp
  | ord r => simp [Nat.div_lt_iff_lt_mul scale_pos]

theorem index_value (x : JSNumber) {k : Nat} (h : x.index? = some k) :
    x.ordinal = k := by
  unfold index? at h
  split at h <;> simp_all

theorem bounds_iff (x : JSNumber) (n : Nat) :
    x.inBounds n = true ↔ ∃ k, x.Position k ∧ k < n := by
  simp only [← position_iff, inBounds, Bool.and_eq_true]
  unfold index?
  split
  next h =>
    obtain ⟨r, hr, ge, lt, _⟩ :=
      (position_iff x x.ordinal).mp (by unfold index?; rw [ite_eq_left h])
    rw [Bool.and_eq_true] at h
    rw [h.1, h.2]
    simp [before, hr, lt, Int.not_lt.mpr ge]
  next h =>
    rw [Bool.and_eq_true] at h
    exact ⟨fun p => (h p.1).elim, by simp⟩

end JSNumber

namespace Outcome
variable {α : Type} [Inhabited α]

def lookup (xs : List α) (key : JSNumber) : Outcome α :=
  ⟨xs[key.ordinal]?.getD default, key.inBounds xs.length, .bounds⟩

theorem run_lookup (xs : List α) (key : JSNumber) :
    (lookup xs key).run = key.index?.bind (fun k => xs[k]?) := by
  have ok := key.bounds_iff xs.length
  simp only [← JSNumber.position_iff] at ok
  cases h : key.index? with
  | none =>
    simp [h] at ok
    simp [lookup, run, ok]
  | some k =>
    simp [h] at ok
    by_cases hi : k < xs.length
    · simp [lookup, run, ok.mpr hi, JSNumber.index_value key h, hi]
    · have hn := mt ok.mp hi
      simp [lookup, run, hn, hi]

theorem lookup_success (xs : List α) (key : JSNumber) (v : α) :
    (lookup xs key).run = some v ↔ ∃ k, key.Position k ∧ xs[k]? = some v := by
  rw [run_lookup]
  simp only [← JSNumber.position_iff]
  cases key.index? <;> simp

end Outcome

namespace Term
variable {α : Type} [Inhabited α]

def byNumber (xs : Term (List α)) (i : Term JSNumber) : Term α :=
  ⟨xs.eval.bind (fun vs => i.eval.bind (fun key => key.index?.bind (fun k => vs[k]?))),
   Outcome.bind xs.out (fun vs => Outcome.bind i.out (Outcome.lookup vs)), by
     simp only [Outcome.run_bind, preserves, Outcome.run_lookup]⟩

@[simp] theorem byNumber_out (xs : Term (List α)) (i : Term JSNumber) :
    (byNumber xs i).out = Outcome.bind xs.out (fun vs => Outcome.bind i.out (Outcome.lookup vs)) :=
  rfl

end Term

attribute [simp] Outcome.lookup JSNumber.inBounds

namespace Binary64
open JSNumber JSNum Rounding

theorem integer_bits (x : Binary64) :
    x.value.isInteger = true ↔ x.Finite ∧ scale ∣ x.magnitudeUnits := by
  rcases x.classify with h | h | h
  · have hf : ¬x.Finite := by unfold Finite IsNaN at *; omega
    simp [JSNumber.isInteger, (x.decode_nan).mpr h, hf]
  · have hf : ¬x.Finite := by unfold Finite Infinite at *; omega
    simp [JSNumber.isInteger, x.infinite_number h, hf]
  · simp [JSNumber.isInteger, x.finite_number h, (finite_iff x).mpr h, h,
      magnitude_units, Nat.dvd_iff_mod_eq_zero]

theorem position_bits (x : Binary64) (k : Nat) :
    x.value.Position k ↔ x.Finite ∧ (x.sign = false ∨ x.IsZero) ∧
      x.magnitudeUnits = k * scale := by
  rcases x.classify with h | h | h
  · have hf : ¬x.Finite := by unfold Finite IsNaN at *; omega
    simp [Position, (x.decode_nan).mpr h, hf]
  · have hf : ¬x.Finite := by unfold Finite Infinite at *; omega
    simp [Position, x.infinite_number h, hf]
  · have hg : 0 ≤ signed x.sign x.magnitude ↔ x.sign = false ∨ x.IsZero := by
      cases x.sign <;> simp [← zero_iff, signed] <;> omega
    simp [Position, x.finite_number h, (finite_iff x).mpr h, h, hg, magnitude_units]

theorem before_bits (x : Binary64) (n : Nat) : x.value.before n = true ↔
    ¬x.IsNaN ∧ ((x.sign = true ∧ ¬ x.IsZero) ∨ x.Finite ∧ x.magnitudeUnits < n * scale) := by
  rw [before_iff, value_raw]
  by_cases h : x.IsNaN
  · simp [(x.decode_nan).mpr h, h]
  have hs : signed x.sign x.magnitude < 0 ↔ x.sign = true ∧ ¬x.IsZero := by
    cases x.sign <;> simp [← zero_iff, signed] <;> omega
  have hr : x.number = .ord (signed x.sign x.magnitude) := by
    rw [number, JSNum.decode, ite_eq_right (mt x.nan_iff.mp h)]
    rfl
  simp [hr, h, hs, finite_iff, magnitude_units]

end Binary64
