import Outcome

/- Well-founded recursion for the explicit n <= 0, n - 1 pattern. The
   termination measure is the nonnegative part of an unbounded bigint. -/
namespace Outcome
variable {α : Type}

theorem decreases (n : Int) (h : 0 < n) :
    (n - 1).toNat < n.toNat := by omega

private def steps (base : Int → Outcome α) (step : Int → Outcome α → Outcome α) :
    Nat → Outcome α
  | 0 => base 0
  | k + 1 => step (k + 1 : Nat) (steps base step k)

def descend (base : Int → Outcome α) (step : Int → Outcome α → Outcome α)
    (n : Int) : Outcome α :=
  if n < 0 then base n else steps base step n.toNat

theorem descend_base (base : Int → Outcome α) (step : Int → Outcome α → Outcome α)
    (n : Int) (h : n ≤ 0) : descend base step n = base n := by
  rcases Int.lt_or_eq_of_le h with lt | eq
  · simp [descend, lt]
  · subst n; rfl

theorem descend_step (base : Int → Outcome α) (step : Int → Outcome α → Outcome α)
    (n : Int) (h : 0 < n) :
    descend base step n = step n (descend base step (n-1)) := by
  unfold descend
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  conv => lhs; rw [show n.toNat = (n-1).toNat + 1 by omega, steps]
  rw [show (((n-1).toNat + 1 : Nat) : Int) = n by omega]

theorem descent_contract (base : Int → Outcome α)
    (step : Int → Outcome α → Outcome α) (post : Int → α → Outcome Bool)
    (initial : ∀ n, n ≤ 0 → Meets (base n) (post n))
    (preserve : ∀ n, 0 < n → ∀ previous, Meets previous (post (n-1)) →
        Meets (step n previous) (post n)) :
    ∀ n, Meets (descend base step n) (post n) := by
  intro n
  induction n using (measure (fun n : Int => n.toNat)).wf.induction with
  | h n ih =>
    by_cases h : n ≤ 0
    · rw [descend_base base step n h]; exact initial n h
    · rw [descend_step base step n (by omega)]
      exact preserve n (by omega) _ (ih (n-1) (decreases n (by omega)))

end Outcome
