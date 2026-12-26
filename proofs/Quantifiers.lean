import Outcome

/- Native Array.every and Array.some on stable, dense inputs. The calls
   stop at the first decisive result, even for a partial predicate. -/
namespace Outcome
variable {α : Type}

def every (p : α → Outcome Bool) : List α → Outcome Bool
  | [] => ret true
  | x :: xs => andThen (p x) (every p xs)

def someIn (p : α → Outcome Bool) : List α → Outcome Bool
  | [] => ret false
  | x :: xs => orElse (p x) (someIn p xs)

theorem run_every (p : α → Outcome Bool) (xs : List α) :
    (every p xs).run = xs.allM (fun x => (p x).run) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [every, run_and, List.allM_cons, ih]
    rfl

theorem run_someIn (p : α → Outcome Bool) (xs : List α) :
    (someIn p xs).run = xs.anyM (fun x => (p x).run) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [someIn, run_or, List.anyM_cons, ih]
    rfl

@[simp] theorem every_value (p : α → Outcome Bool) (xs : List α) :
    (every p xs).value = xs.all (fun x => (p x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (p x).value <;> simp [every, ih, h]

@[simp] theorem someIn_value (p : α → Outcome Bool) (xs : List α) :
    (someIn p xs).value = xs.any (fun x => (p x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (p x).value <;> simp [someIn, ih, h]

@[simp] theorem every_ok (p : α → Outcome Bool) (xs : List α)
    (total : ∀ x, (p x).ok = true) : (every p xs).ok = true := by
  induction xs <;> simp_all [every]

@[simp] theorem someIn_ok (p : α → Outcome Bool) (xs : List α)
    (total : ∀ x, (p x).ok = true) : (someIn p xs).ok = true := by
  induction xs <;> simp_all [someIn]

theorem every_iff (p : α → Outcome Bool) (xs : List α) :
    (every p xs).run = some true ↔ ∀ x ∈ xs, (p x).run = some true := by
  induction xs with
  | nil => simp [every, run]
  | cons x xs ih =>
    rw [every, run_and]
    cases h : (p x).run with
    | none => simp [h]
    | some b => cases b <;> simp [ih, h]

theorem someIn_false_iff (p : α → Outcome Bool) (xs : List α) :
    (someIn p xs).run = some false ↔ ∀ x ∈ xs, (p x).run = some false := by
  induction xs with
  | nil => simp [someIn, run]
  | cons x xs ih =>
    rw [someIn, run_or]
    cases h : (p x).run with
    | none => simp [h]
    | some b => cases b <;> simp [ih, h]

theorem someIn_iff (p : α → Outcome Bool) (xs : List α)
    (total : ∀ x, (p x).ok = true) :
    (someIn p xs).run = some true ↔ ∃ x ∈ xs, (p x).run = some true := by
  simp [run, total]

theorem every_append (p : α → Outcome Bool) (xs ys : List α) :
    every p (xs ++ ys) = andThen (every p xs) (every p ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, every, ih, every]
    cases h : (p x).value <;> cases ho : (p x).ok <;> simp [h, ho]

theorem someIn_append (p : α → Outcome Bool) (xs ys : List α) :
    someIn p (xs ++ ys) = orElse (someIn p xs) (someIn p ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, someIn, ih, someIn]
    cases h : (p x).value <;> cases ho : (p x).ok <;> simp [h, ho]

theorem every_stops (p : α → Outcome Bool) (xs ys : List α)
    (h : (every p xs).run = some false) :
    (every p (xs ++ ys)).run = some false := by
  rw [every_append, run_and, h]
  rfl

theorem someIn_stops (p : α → Outcome Bool) (xs ys : List α)
    (h : (someIn p xs).run = some true) :
    (someIn p (xs ++ ys)).run = some true := by
  rw [someIn_append, run_or, h]
  rfl

end Outcome
