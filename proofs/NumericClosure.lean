import Quotient

/- Arithmetic stays within the representable ranks of binary64. This also
   supplies the state invariant for numeric accumulators in loops. -/
namespace Rounding

theorem round_le (n d : Nat) : round n d ≤ infinity := by
  unfold round choose
  split <;> try omega
  split <;> omega

end Rounding

namespace JSNum
open Rounding

@[simp] theorem valid_neg (x : JSNum) : x.neg.Valid ↔ x.Valid := by
  cases x <;> simp

@[simp] theorem valid_rounded (z : Int) (d : Nat) : (ord (rounded z d)).Valid := by
  simp only [Valid, rounded, signed_abs]
  exact round_le ..

@[simp] theorem valid_add (x y : JSNum) : (x.add y).Valid := by
  cases x <;> cases y <;> simp only [add, addRanks] <;> try trivial
  split
  · split <;> simp [*]
  · split
    · simp [*]
    · exact valid_rounded _ _

@[simp] theorem valid_mul (x y : JSNum) : (x.mul y).Valid := by
  cases x <;> cases y <;> simp only [mul, mulRanks] <;> try trivial
  split
  · split <;> simp
  · exact valid_rounded _ _

end JSNum

namespace JSNumber
open Rounding

-- The negative-zero bit is symmetric in both operations. These
-- equalities do not authorize a change in association.
@[grind =] theorem add_comm (x y : JSNumber) : x.add y = y.add x := by
  rw [add, add, JSNum.add_comm, Bool.and_comm]

@[grind =] theorem mul_comm (x y : JSNumber) : x.mul y = y.mul x := by
  rw [mul, mul, JSNum.mul_comm]
  cases x.negative <;> cases y.negative <;> rfl

@[simp] theorem valid_neg (x : JSNumber) : x.neg.Valid ↔ x.Valid := by
  rw [Valid, neg_raw, JSNum.valid_neg]; rfl

@[simp] theorem valid_add (x y : JSNumber) : (x.add y).Valid := by
  rw [Valid, add_raw]
  exact JSNum.valid_add ..

@[simp] theorem valid_sub (x y : JSNumber) : (x.sub y).Valid := valid_add x y.neg

@[simp] theorem valid_mul (x y : JSNumber) : (x.mul y).Valid := by
  rw [Valid, mul_raw]
  exact JSNum.valid_mul ..

theorem valid_magnitude (s : Bool) (m : Nat) (h : m ≤ infinity) :
    (magnitudeValue s m).Valid := by
  rw [Valid, raw_magnitude, JSNum.Valid, JSNum.signed_abs]
  exact h

theorem valid_quotient (a b : Nat) (s : Bool) : (quotientOf a b s).Valid := by
  unfold quotientOf
  split
  · exact True.intro
  · split
    · exact valid_magnitude _ _ (Nat.le_refl _)
    · split
      · exact valid_magnitude _ _ (Nat.zero_le _)
      · exact valid_magnitude _ _ (round_le ..)

@[simp] theorem valid_div (x y : JSNumber) : (x.div y).Valid := by
  unfold div
  split
  · exact valid_quotient ..
  · exact True.intro

@[simp] theorem valid_rem (x y : JSNumber) (hx : x.Valid) : (x.rem y).Valid := by
  unfold rem
  split
  · split
    · exact True.intro
    · split
      · exact hx
      · exact valid_magnitude _ _ (round_le ..)
  · exact True.intro

theorem arithmetic_bits (x y : Binary64) :
    ∀ z ∈ [x.value.neg, x.value.add y.value, x.value.sub y.value,
           x.value.mul y.value, x.value.div y.value, x.value.rem y.value],
      ∃ bits : Binary64, bits.value = z := by
  intro z hz
  rw [← Binary64.represents_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (valid_neg _).mpr x.valid
  · exact valid_add ..
  · exact valid_sub ..
  · exact valid_mul ..
  · exact valid_div ..
  · exact valid_rem _ _ x.valid

end JSNumber
