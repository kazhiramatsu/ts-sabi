import ScalarSequence
import Conversion

/- Equivalence between the natural-length comparison rules and ordinary
   number comparisons on every exactly representable native length. -/
namespace JSNumber
open Rounding JSNum

theorem length_rank (n : Nat) (bound : n ≤ 2 ^ 53) :
    ∃ m : Nat, fromBig n = .ord m ∧ m < infinity ∧ units m = n * scale := by
  refine ⟨round (n * scale) 1, ?_, JSNum.exact_integer _ bound⟩
  simp [fromBig, signed]; omega

theorem length_eq (x : JSNumber) (n : Nat) (bound : n ≤ 2 ^ 53) :
    x.equalLength n = x.eq (fromBig n) := by
  obtain ⟨m, hm, lt, grid⟩ := length_rank n bound
  rw [Bool.eq_iff_iff, equal_length_iff, Position, hm, eq]
  cases x.raw with
  | nan => simp
  | ord i =>
    simp only [JSNum.ord.injEq, raw_ord, eq_ord, beq_iff_eq]
    constructor
    · rintro ⟨_, rfl, _, _, onGrid⟩
      have := units_injective (onGrid.trans grid.symm)
      omega
    · rintro rfl
      exact ⟨_, rfl, by omega, lt, grid⟩

theorem before_length (x : JSNumber) (n : Nat) (bound : n ≤ 2 ^ 53) :
    x.before n = x.lt (fromBig n) := by
  obtain ⟨m, hm, lt, grid⟩ := length_rank n bound
  rw [Bool.eq_iff_iff, before_iff, hm, JSNumber.lt]
  cases x.raw with
  | nan => simp
  | ord i =>
    simp only [JSNum.ord.injEq, raw_ord, JSNum.lt, decide_eq_true_eq]
    constructor
    · rintro ⟨_, rfl, h⟩
      by_cases small : i.natAbs < m
      · omega
      have := units_mono (Nat.le_of_not_lt small)
      omega
    · intro h
      refine ⟨_, rfl, ?_⟩
      by_cases hn : i < 0
      · exact Or.inl hn
      · exact Or.inr ⟨by omega, grid ▸ units_strict (show i.natAbs < m by omega)⟩

end JSNumber

namespace Source.Scalar.Binary

def numeric (x y : JSNumber) : Binary → Bool
  | .eq => x.eq y
  | .ne => !(x.eq y)
  | .lt => x.lt y
  | .gt => y.lt x
  | .le => x.le y
  | .ge => y.le x
  | _ => false

theorem numeric_reverse (x y : JSNumber) (op : Binary) :
    op.reverse.numeric x y = op.numeric y x := by
  cases op <;> simp [numeric, reverse]
  all_goals cases x.raw <;> cases y.raw <;> simp [BEq.comm]

theorem length_number (x : JSNumber) (n : Nat) (hn : n ≤ 2 ^ 53) (op : Binary) :
    op.numberTest x n = op.numeric x (JSNumber.fromBig n) := by
  obtain ⟨m, hm, _⟩ := JSNumber.length_rank n hn
  cases op <;> simp only [numberTest, numeric, JSNumber.length_eq x n hn, JSNumber.before_length x n hn, hm]
  all_goals
    simp only [JSNumber.isNaN, JSNumber.lt, JSNumber.eq, JSNumber.le, JSNumber.raw_ord]
    cases x.raw <;> simp [JSNum.isNaN] <;> grind

theorem length_length (m n : Nat) (hm : m ≤ 2 ^ 53) (hn : n ≤ 2 ^ 53) (op : Binary) :
    op.natTest m n = op.numeric (JSNumber.fromBig m) (JSNumber.fromBig n) := by
  obtain ⟨a, ha, _, ua⟩ := JSNumber.length_rank m hm
  obtain ⟨b, hb, _, ub⟩ := JSNumber.length_rank n hn
  have lt (i j x y : Nat) (u : Rounding.units i = x * JSNum.scale)
      (v : Rounding.units j = y * JSNum.scale) : i < j ↔ x < y := by
    constructor
    · intro h
      have small := Rounding.units_strict h
      rw [u, v] at small
      exact (Nat.mul_lt_mul_right JSNum.scale_pos).mp small
    · intro h
      have small := Nat.mul_lt_mul_of_pos_right h JSNum.scale_pos
      rw [← u, ← v] at small
      exact Nat.lt_of_not_le fun h => Nat.not_lt_of_le (Rounding.units_mono h) small
  have l := lt _ _ _ _ ua ub
  have r := lt _ _ _ _ ub ua
  rw [ha, hb, Bool.eq_iff_iff]
  clear ha hb ua ub hm hn lt
  cases op <;> simp [natTest, numeric] <;> omega

end Source.Scalar.Binary

namespace JSNumber

theorem length_index (n : Nat) (h : n ≤ 2 ^ 53) :
    (fromBig n).index? = some n := by
  rw [position_iff, ← equal_length_iff, length_eq _ _ h]
  obtain ⟨m, hm, _⟩ := length_rank n h
  simp [hm]

@[simp] theorem exact_length (n : Nat) (bound : n < 9007199254740992) :
    (JSNumber.fromBig n).equalLength n = true := by
  rw [JSNumber.equal_length_iff, ← JSNumber.position_iff]
  exact JSNumber.length_index n (by omega)

theorem length_bounds (n length : Nat) (h : n ≤ 2 ^ 53) :
    (fromBig n).inBounds length = decide (n < length) := by
  rw [Bool.eq_iff_iff, bounds_iff]
  simp [← position_iff, length_index n h]

end JSNumber

namespace Term
variable {α : Type} [Inhabited α]

theorem literal_index (xs : Term (List α)) (n : Nat) (h : n ≤ 2 ^ 53) :
    (byNumber xs (ret (JSNumber.fromBig n))).out = (atIndex xs n).out := by
  have ordinal := JSNumber.index_value _ (JSNumber.length_index n h)
  rw [byNumber_out, atIndex_out, Outcome.atIndex]
  congr 1
  funext vs
  simp only [ret_out, Outcome.bind, Outcome.ret, Outcome.lookup, ordinal, JSNumber.length_bounds n _ h]
  simp

end Term
