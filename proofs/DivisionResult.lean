import Division

/- A contract may choose the sign restriction with one conditional. At a
   zero dividend only one inequality is then explicit. Reconstruction and
   the strict magnitude bound force a zero remainder. -/
namespace BigDivision
variable {a b q r : Int}

theorem truncated_of_sign (nonzero : b ≠ 0) (rebuild : b * q + r = a)
    (small : r.natAbs < b.natAbs)
    (pos : 0 ≤ a → 0 ≤ r) (neg : a < 0 → r ≤ 0) : Truncated a b q r := by
  refine ⟨nonzero, rebuild, small, pos, ?_⟩
  intro le
  by_cases h : a < 0
  · exact neg h
  have dvd : b ∣ r := by
    refine ⟨-q, ?_⟩
    rw [Int.mul_neg]
    omega
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd small
  omega

theorem sign_iff (a b q r : Int) :
    Truncated a b q r ↔ b ≠ 0 ∧ b * q + r = a ∧
      (0 < b → -b < r ∧ r < b) ∧ (b < 0 → b < r ∧ r < -b) ∧
      (0 ≤ a → 0 ≤ r) ∧ (a < 0 → r ≤ 0) := by
  constructor
  · rintro ⟨nz, eq, small, pos, neg⟩
    exact ⟨nz, eq, by omega, by omega, pos, fun h => neg (by omega)⟩
  · rintro ⟨nz, eq, hp, hn, pos, neg⟩
    exact truncated_of_sign nz eq (by omega) pos neg

theorem same_result {α : Type} (a b : Int) {f : Int → Int → α} {q r q' r' : Int}
    (nonzero : b ≠ 0) (eq : b * q + r = a) (eq' : b * q' + r' = a)
    (bp : 0 < b → -b < r ∧ r < b) (bn : b < 0 → b < r ∧ r < -b)
    (bp' : 0 < b → -b < r' ∧ r' < b) (bn' : b < 0 → b < r' ∧ r' < -b)
    (ap : 0 ≤ a → 0 ≤ r) (an : a < 0 → r ≤ 0)
    (ap' : 0 ≤ a → 0 ≤ r') (an' : a < 0 → r' ≤ 0) :
    f q r = f q' r' := by
  have left := (sign_iff _ _ _ _).mpr ⟨nonzero, eq, bp, bn, ap, an⟩
  have right := (sign_iff _ _ _ _).mpr ⟨nonzero, eq', bp', bn', ap', an'⟩
  obtain ⟨rfl, rfl⟩ := unique left right
  rfl

def QuotientLaw (a b q : Int) : Prop :=
  let r := a - q * b
  (0 < b → -b < r ∧ r < b) ∧ (b < 0 → b < r ∧ r < -b) ∧
    (0 ≤ a → 0 ≤ r) ∧ (a < 0 → r ≤ 0)

theorem quotient_law (a b q : Int) (nz : b ≠ 0) :
    QuotientLaw a b q ↔ Truncated a b q (a - q * b) := by
  rw [sign_iff]
  have rebuild : b * q + (a - q * b) = a := by rw [Int.mul_comm]; omega
  simp only [QuotientLaw, nz, rebuild, ne_eq, not_false_eq_true, true_and]

theorem same_quotient (a b : Int) {q q' : Int} (zero : b = 0 → q = q')
    (left : b ≠ 0 → QuotientLaw a b q) (right : b ≠ 0 → QuotientLaw a b q') : q = q' := by
  by_cases nz : b = 0
  · exact zero nz
  exact (unique ((quotient_law _ _ _ nz).mp (left nz))
    ((quotient_law _ _ _ nz).mp (right nz))).1

end BigDivision
