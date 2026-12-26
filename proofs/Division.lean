import Outcome

/- A division specification independent of the evaluation operators.
   The remainder has the dividend's sign or is zero, including when
   the divisor is negative. -/
namespace BigDivision

-- Keep truncation distinct from Euclidean division when automating
-- inequalities. Both definitions reduce by computation for witnesses.
def quot (a b : Int) := a.tdiv b
def rem (a b : Int) := a.tmod b

def Truncated (a b q r : Int) : Prop :=
  b ≠ 0 ∧ b * q + r = a ∧ r.natAbs < b.natAbs ∧
  (0 ≤ a → 0 ≤ r) ∧ (a ≤ 0 → r ≤ 0)

theorem remainder_bound (a b : Int) (h : b ≠ 0) :
    (a.tmod b).natAbs < b.natAbs := by
  rw [Int.natAbs_tmod]
  exact Nat.mod_lt _ (by omega)

theorem remainder_nonpos (a b : Int) (h : a ≤ 0) : a.tmod b ≤ 0 := by
  have hn := Int.tmod_nonneg (a := -a) b (by omega)
  rw [Int.neg_tmod] at hn
  omega

theorem truncated (a b : Int) (h : b ≠ 0) : Truncated a b (a.tdiv b) (a.tmod b) :=
  ⟨h, Int.mul_tdiv_add_tmod a b, remainder_bound a b h,
    Int.tmod_nonneg b, remainder_nonpos a b⟩

-- Expose the inequalities directly in the language of bigint contracts.
theorem remainder_laws (a b : Int) (h : b ≠ 0) :
    (0 < b → -b < rem a b ∧ rem a b < b) ∧
    (b < 0 → b < rem a b ∧ rem a b < -b) ∧
    (0 ≤ a → 0 ≤ rem a b) ∧ (a ≤ 0 → rem a b ≤ 0) := by
  unfold rem
  obtain ⟨_, _, hlt, hpos, hneg⟩ := truncated a b h
  omega

grind_pattern remainder_laws => rem a b

@[simp] theorem quot_mul (a b : Int) : quot a b * b = a - rem a b :=
  Int.tdiv_mul_self a b

@[simp] theorem mul_quot (a b : Int) : b * quot a b = a - rem a b := by
  rw [Int.mul_comm, quot_mul]

theorem unique {a b q r q' r' : Int} (h : Truncated a b q r) (h' : Truncated a b q' r') :
    q = q' ∧ r = r' := by
  obtain ⟨hb, heq, hlt, hpos, hneg⟩ := h
  obtain ⟨_, heq', hlt', hpos', hneg'⟩ := h'
  have hd : b ∣ r - r' := by
    refine ⟨q' - q, ?_⟩
    rw [Int.mul_sub]
    omega
  have hsmall : (r-r').natAbs < b.natAbs := by omega
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hsmall
  exact ⟨(Int.mul_eq_mul_left_iff hb).mp (by omega), by omega⟩

def Canonical (a b z : Int) : Prop :=
  0 ≤ z ∧ z < b.natAbs ∧ b ∣ a - z

theorem canonical_unique {a b z z' : Int} (hz : Canonical a b z)
    (hz' : Canonical a b z') : z = z' := by
  obtain ⟨_, _, hd⟩ := hz
  obtain ⟨_, _, hd'⟩ := hz'
  have h : b ∣ z - z' := by
    rw [show z - z' = (a - z') - (a - z) by omega]
    exact Int.dvd_sub hd' hd
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
  omega

-- The executable specification in division.ts characterizes the unique
-- nonnegative representative, even with a negative divisor.
theorem canonical_iff (a b z : Int) (hb : b ≠ 0) :
    Canonical a b z ↔
      0 ≤ z ∧ z < b.natAbs ∧ (z = rem a b ∨ z = rem a b + b.natAbs) := by
  have hd : b ∣ a - rem a b := ⟨quot a b, (mul_quot a b).symm⟩
  have hd' : b ∣ a - (rem a b + b.natAbs) := by
    rw [← Int.sub_sub]
    exact Int.dvd_sub hd Int.dvd_natAbs_self
  constructor
  · intro h
    have hlt : (rem a b).natAbs < b.natAbs := remainder_bound a b hb
    refine ⟨h.1, h.2.1, ?_⟩
    by_cases hs : 0 ≤ rem a b
    · exact Or.inl (canonical_unique h ⟨hs, by omega, hd⟩)
    · exact Or.inr (canonical_unique h ⟨by omega, by omega, hd'⟩)
  · rintro ⟨hn, hl, rfl | rfl⟩
    · exact ⟨hn, hl, hd⟩
    · exact ⟨hn, hl, hd'⟩

open Outcome

theorem evaluation_iff (a b q r : Int) :
    ((withDivisor (ret a) (ret b) quot).run = some q ∧
     (withDivisor (ret a) (ret b) rem).run = some r) ↔ Truncated a b q r := by
  by_cases h : b = 0
  · simp [h, run, Truncated]
  · simp only [run_divisor, run_ret, Option.bind_some, ite_eq_right h, Option.some.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact truncated _ _ h
    · exact unique (truncated _ _ h)

-- Simplify the pure integer operation under a short-circuit guard.
-- Term.withDivisor still throws before calling it for a zero divisor.
theorem tdiv_same (a : Int) : a.tdiv a = if a = 0 then 0 else 1 := by
  by_cases h : a = 0
  · subst a
    rfl
  · simp [h]

theorem quot_same (a : Int) : quot a a = if a = 0 then 0 else 1 := tdiv_same a

theorem rem_same (a : Int) : rem a a = 0 := Int.tmod_self

end BigDivision
