import Initial
import Countdown

/- Congruence rules for comparing the payloads of two computations.
   They are used only after each program has been proved successful
   separately. The payload of a failed computation is not a result. -/
namespace Outcome
variable {α β : Type}

theorem fold_values {f g : α → β → Outcome α} {initial : α} {xs : List β}
    (same : ∀ a x, (f a x).value = (g a x).value) :
    (fold f initial xs).value = (fold g initial xs).value := by
  induction xs generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    simp only [fold, bind, same, ih]

theorem start_values {f g : α → β → Outcome α} {x y : Outcome α} {xs : List β}
    (base : x.value = y.value) (same : ∀ a v, (f a v).value = (g a v).value) :
    (start x f xs).value = (start y g xs).value := by
  simp only [start, bind, base]
  exact fold_values same

theorem descend_values {p q : Int → Outcome α} {f g : Int → Outcome α → Outcome α} {n : Int}
    (base : ∀ k, k ≤ 0 → (p k).value = (q k).value)
    (step : ∀ k, 0 < k → ∀ x y, x.value = y.value → (f k x).value = (g k y).value) :
    (descend p f n).value = (descend q g n).value := by
  induction n using (measure (fun n : Int => n.toNat)).wf.induction with
  | h n ih =>
    by_cases h : n ≤ 0
    · rw [descend_base p f n h, descend_base q g n h]
      exact base n h
    · have pos := Int.lt_of_not_ge h
      rw [descend_step p f n pos, descend_step q g n pos]
      exact step n pos _ _ (ih _ (decreases n pos))

end Outcome
