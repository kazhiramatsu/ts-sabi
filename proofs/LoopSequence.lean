import GuardedLoop

/- Each loop step can contain several eager writes and local constants.
   A failed write remains observable even if its value is discarded.
   Boolean assignments are different. Once the accumulator has a
   decisive value, visiting more elements cannot force the predicate. -/
namespace Term
variable {α β γ : Type}

theorem eager_step (init : Term α) (next : α → Term β) (last : Term γ) :
    (bind init fun a => bind (next a) fun _ => last).execute =
      init.execute.bind fun a => (next a).execute.bind fun _ => last.execute := by
  simp only [execute_bind]

theorem eager_fault (init : Term α) (next : α → Term β) (last : β → Term γ) (f : Fault) :
    (bind init fun a => bind (next a) last).execute = .error f ↔
      init.execute = .error f ∨
      (∃ a, init.execute = .ok a ∧ (next a).execute = .error f) ∨
      ∃ a b, init.execute = .ok a ∧ (next a).execute = .ok b ∧ (last b).execute = .error f := by
  simp only [execute_bind]
  cases init.execute with
  | error => simp [Except.bind]
  | ok a =>
    cases h : (next a).execute <;> simp [Except.bind, h]

def accumulateOr (p : α → Term Bool) (seen : Bool) (x : α) :=
  orElse (ret seen) (p x)

def accumulateAnd (p : α → Term Bool) (seen : Bool) (x : α) :=
  andThen (ret seen) (p x)

theorem fold_or (p : α → Term Bool) (xs : List α) (initial : Bool) :
    (fold (accumulateOr p) initial xs).execute =
      if initial then .ok true else xs.anyM (fun x => (p x).execute) := by
  induction xs generalizing initial with
  | nil => cases initial <;> rfl
  | cons x xs ih =>
    rw [execute_fold_cons]
    simp only [ih]
    cases initial with
    | true => rfl
    | false =>
      rw [List.anyM_cons]
      change (p x).execute.bind _ = _
      cases (p x).execute with
      | error => rfl
      | ok b => cases b <;> rfl

theorem fold_and (p : α → Term Bool) (xs : List α) (initial : Bool) :
    (fold (accumulateAnd p) initial xs).execute =
      if initial then xs.allM (fun x => (p x).execute) else .ok false := by
  induction xs generalizing initial with
  | nil => cases initial <;> rfl
  | cons x xs ih =>
    rw [execute_fold_cons]
    simp only [ih]
    cases initial with
    | false => rfl
    | true =>
      rw [List.allM_cons]
      change (p x).execute.bind _ = _
      cases (p x).execute with
      | error => rfl
      | ok b => cases b <;> rfl

theorem or_some (p : α → Term Bool) (xs : List α) :
    (fold (accumulateOr p) false xs).execute = (someIn p xs).execute := by
  rw [fold_or, execute_someIn]; rfl

theorem and_every (p : α → Term Bool) (xs : List α) :
    (fold (accumulateAnd p) true xs).execute = (every p xs).execute := by
  rw [fold_and, execute_every]; rfl

@[simp] theorem guarded_value {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    (x y : α) : (decide (x = y) || (x != y)) = true := by
  by_cases h : x = y <;> simp [h]

end Term
