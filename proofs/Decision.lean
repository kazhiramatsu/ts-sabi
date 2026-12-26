import Transform

namespace Outcome
variable {α : Type}

-- A predicate can fail before the first decisive answer. The prefix
-- preceding a decision or fault must have been tested successfully.
def searchUntil (stop : Bool) (p : α → Outcome Bool) : List α → Outcome Bool
  | [] => ret (!stop)
  | x :: xs => bind (p x) fun b =>
    if b = stop then ret b else searchUntil stop p xs

theorem search_run (stop : Bool) (p : α → Outcome Bool) (xs : List α) :
    (searchUntil stop p xs).run =
      (if stop then someIn p xs else every p xs).run := by
  induction xs with
  | nil => cases stop <;> rfl
  | cons x xs ih =>
    rw [searchUntil, run_bind]
    cases stop <;> simp only [Bool.false_eq_true, ite_false, ite_true, every, someIn,
      run_and, run_or] at *
    all_goals
      cases (p x).run with
      | none => rfl
      | some b => cases b <;> simp [ih] <;> rfl

theorem search_fault (stop : Bool) (p : α → Outcome Bool) (xs : List α) :
    (searchUntil stop p xs).failure =
      (if stop then someIn p xs else every p xs).failure := by
  induction xs with
  | nil => cases stop <;> rfl
  | cons x xs ih =>
    rw [searchUntil, failure_bind]
    cases stop <;> simp only [Bool.false_eq_true, ite_false, ite_true, every, someIn,
      andThen, orElse, failure_branch] at *
    all_goals cases (p x).value <;> simp [ih]

def First (stop : Bool) (p : α → Outcome Bool) (xs : List α) (test : α → Prop) : Prop :=
  ∃ before x after, xs = before ++ x :: after ∧
    (∀ y ∈ before, (p y).run = some (!stop)) ∧ test x

theorem first_cons (stop : Bool) (p : α → Outcome Bool) (xs : List α) (x : α)
    (test : α → Prop) : First stop p (x :: xs) test ↔
    test x ∨ ((p x).run = some (!stop) ∧ First stop p xs test) := by
  constructor
  · rintro ⟨_ | ⟨y, ys⟩, z, rest, h, ok, endTest⟩
    · simp_all
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, eq⟩ := h
      exact Or.inr ⟨ok x (by simp), ys, z, rest, eq, fun v hv => ok v (by simp [hv]), endTest⟩
  · rintro (h | ⟨hx, ys, z, rest, eq, ok, hz⟩)
    · exact ⟨[], x, xs, rfl, by simp, h⟩
    · exact ⟨x :: ys, z, rest, by simp [eq], by simpa [hx] using ok, hz⟩

theorem fault_iff_first (stop : Bool) (p : α → Outcome Bool) (xs : List α) (fault : Fault) :
    (if stop then someIn p xs else every p xs).failure = some fault ↔
      First stop p xs (fun x => (p x).failure = some fault) := by
  rw [← search_fault]
  induction xs with
  | nil => simp [First, searchUntil, failure]
  | cons x xs ih =>
    rw [first_cons, searchUntil, failure_bind]
    by_cases h : (p x).value = stop
    · cases ho : (p x).ok <;> simp [failure, run, ho, h]
    have hn : (p x).value = !stop := by cases stop <;> cases hv : (p x).value <;> simp_all
    cases ho : (p x).ok <;> simp [h, ho, run, ih]
    all_goals simp [failure, ho, hn]

end Outcome

namespace Outcome
variable {α : Type}

theorem decided_iff_first (stop : Bool) (p : α → Outcome Bool) (xs : List α) :
    (if stop then someIn p xs else every p xs).run = some stop ↔
      First stop p xs (fun x => (p x).run = some stop) := by
  rw [← search_run]
  induction xs with
  | nil => simp [First, searchUntil, run]
  | cons x xs ih =>
    rw [first_cons, searchUntil, run_bind]
    cases h : (p x).run with
    | none => simp
    | some b => cases stop <;> cases b <;> simp [ih] <;> rfl

end Outcome

namespace Outcome
variable {α : Type}

-- Filtering evaluates every callback. These equivalences need successful
-- filtering, since the quantifiers may skip a fault in the suffix.
theorem every_filter {p : α → Outcome Bool} {xs ys : List α}
    (h : (filterList p xs).run = some ys) :
    (every p xs).run = some true ↔ ys.length = xs.length := by
  obtain ⟨ok, rfl⟩ := (filterList_iff ..).mp h
  rw [every_iff, List.length_filter_eq_length_iff]
  exact forall_congr' fun x => forall_congr' fun hx => by simp [run, ok x hx]

theorem some_filter {p : α → Outcome Bool} {xs ys : List α}
    (h : (filterList p xs).run = some ys) :
    (someIn p xs).run = some false ↔ ys = [] := by
  obtain ⟨ok, rfl⟩ := (filterList_iff ..).mp h
  rw [someIn_false_iff, List.filter_eq_nil_iff]
  exact forall_congr' fun x => forall_congr' fun hx => by simp [run, ok x hx]

theorem every_some_dual (p : α → Outcome Bool) (xs : List α) :
    (every p xs).run = (someIn (fun x => unary (p x) Bool.not) xs).run.map Bool.not := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [every, run_and, ih, someIn, run_or, run_unary]
    cases (p x).run with
    | none => rfl
    | some b => cases b <;> rfl

end Outcome
