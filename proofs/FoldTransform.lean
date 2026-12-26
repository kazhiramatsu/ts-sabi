import EagerQueries
import IterationComparison

namespace Outcome
variable {α β γ : Type}

theorem fold_total (step : α → β → Outcome α) (s : α) (xs : List β)
    (safe : ∀ a x, (step a x).ok = true) : (fold step s xs).ok = true := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [fold, bind_success _ _ (safe s x)]
    exact ih _

theorem map_then_fold (f : β → Outcome γ) (step : α → γ → Outcome α)
    (s : α) (xs : List β) (safe : ∀ x ∈ xs, (f x).ok = true) :
    bind (mapList f xs) (fold step s) =
      fold (fun a x => bind (f x) (step a)) s xs := by
  rw [bind_success _ _ (by simpa using safe), mapList_value]
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at safe
    rw [List.map_cons, fold, fold, bind_success _ _ safe.1]
    exact congrArg (bind _) (funext fun a => ih a safe.2)

theorem filter_then_fold (p : β → Outcome Bool) (step : α → β → Outcome α)
    (s : α) (xs : List β) (safe : ∀ x ∈ xs, (p x).ok = true) :
    bind (filterList p xs) (fold step s) =
      fold (fun a x => bind (p x) (fun b => if b then step a x else ret a)) s xs := by
  rw [bind_success _ _ (by simpa using safe), filterList_value]
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at safe
    rw [List.filter_cons, fold, bind_success _ _ safe.1]
    cases test : (p x).value
    · simp only [Bool.false_eq_true, ite_false, bind_success (ret s) _ rfl]
      exact ih s safe.2
    · simp only [ite_true, fold]
      exact congrArg (bind _) (funext fun a => ih a safe.2)

-- These equations operate on values whose preprocessing has already
-- succeeded. The first fault from the reducer itself is preserved.
theorem fold_map (f : β → γ) (step : α → γ → Outcome α) (s : α) (xs : List β) :
    fold step s (xs.map f) = fold (fun a x => step a (f x)) s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, fold, fold]
    exact congrArg (bind _) (funext ih)

theorem fold_filter (p : β → Bool) (step : α → β → Outcome α) (s : α) (xs : List β) :
    fold step s (xs.filter p) =
      fold (fun a x => branch (ret (p x)) (step a x) (ret a)) s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons, fold]
    cases test : p x
    · simp only [Bool.false_eq_true, ite_false, branch, ret, Bool.true_and,
        ite_true, bind]
      exact ih s
    · simp only [ite_true, fold, branch, ret, Bool.true_and]
      exact congrArg (bind _) (funext ih)

end Outcome
