import Iteration

/- A search evaluates tests in order until a hit, a fault or exhaustion.
   The selected return expression may itself fail. Its environment has
   the matching element and the actual zero-based index. The default
   expression is evaluated only when every test returned false. -/
namespace Term
variable {α β : Type}

def firstFrom (p : α → Term Bool) (hit : Nat → α → Term β) (miss : Term β)
    (start : Nat) (xs : List α) :=
  bind (locate p xs) fun found =>
    match found with
    | none => miss
    | some (i, x) => hit (start + i) x

def firstReturn (p : α → Term Bool) (hit : JSNumber → α → Term β) (miss : Term β)
    (xs : List α) :=
  firstFrom p (fun i => hit (JSNumber.fromBig i)) miss 0 xs

theorem first_nil (p : α → Term Bool) (hit : Nat → α → Term β) (miss : Term β) (n : Nat) :
    (firstFrom p hit miss n []).execute = miss.execute := by
  rw [firstFrom, execute_bind]
  rfl

theorem first_cons (p : α → Term Bool) (hit : Nat → α → Term β) (miss : Term β)
    (n : Nat) (x : α) (xs : List α) :
    (firstFrom p hit miss n (x :: xs)).execute =
      (p x).execute.bind fun test =>
        if test then (hit n x).execute else (firstFrom p hit miss (n + 1) xs).execute := by
  simp only [firstFrom, execute_bind, execute_locate]
  cases (p x).execute with
  | error => rfl
  | ok test =>
    cases test with
    | true => rfl
    | false =>
      cases (locate p xs).execute with
      | error => rfl
      | ok found =>
        cases found with
        | none => rfl
        | some pair =>
          rcases pair with ⟨k, y⟩
          simp [Except.bind, Except.map, Locate.next, Nat.add_assoc, Nat.add_comm 1]

def walk (p : α → Term Bool) (hit : Nat → α → Term β) (miss : Term β) :
    Nat → List α → Except Fault β
  | _, [] => miss.execute
  | i, x :: xs =>
    (p x).execute.bind fun test =>
      if test then (hit i x).execute else walk p hit miss (i + 1) xs

theorem walk_first (p : α → Term Bool) (hit : Nat → α → Term β) (miss : Term β)
    (i : Nat) (xs : List α) :
    walk p hit miss i xs = (firstFrom p hit miss i xs).execute := by
  induction xs generalizing i with
  | nil => exact (first_nil _ _ _ _).symm
  | cons x xs ih => simp only [walk, first_cons, ih]

theorem first_after (p : α → Term Bool) (hit : Nat → α → Term β) (miss : Term β)
    (i : Nat) (before after : List α)
    (skip : ∀ x ∈ before, (p x).execute = .ok false) :
    (firstFrom p hit miss i (before ++ after)).execute =
      (firstFrom p hit miss (i + before.length) after).execute := by
  induction before generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, first_cons, skip _ List.mem_cons_self]
    have tail := ih (i + 1) (fun y h => skip y (List.mem_cons_of_mem _ h))
    rw [List.length_cons, Nat.add_right_comm i 1, Nat.add_assoc] at *
    exact tail

theorem first_hit (p : α → Term Bool) (hit : JSNumber → α → Term β) (miss : Term β)
    (before : List α) (x : α) (after : List α)
    (skip : ∀ y ∈ before, (p y).execute = .ok false) (found : (p x).execute = .ok true) :
    (firstReturn p hit miss (before ++ x :: after)).execute =
      (hit (JSNumber.fromBig before.length) x).execute := by
  rw [firstReturn, first_after _ _ _ _ _ _ skip, Nat.zero_add, first_cons, found]
  rfl

theorem first_miss (p : α → Term Bool) (hit : JSNumber → α → Term β) (miss : Term β)
    (xs : List α) (skip : ∀ x ∈ xs, (p x).execute = .ok false) :
    (firstReturn p hit miss xs).execute = miss.execute := by
  rw [firstReturn, ← List.append_nil xs, first_after _ _ _ _ _ _ skip, first_nil]

theorem first_fault (p : α → Term Bool) (hit : JSNumber → α → Term β) (miss : Term β)
    (before : List α) (x : α) (after : List α) (f : Fault)
    (skip : ∀ y ∈ before, (p y).execute = .ok false) (failed : (p x).execute = .error f) :
    (firstReturn p hit miss (before ++ x :: after)).execute = .error f := by
  rw [firstReturn, first_after _ _ _ _ _ _ skip, first_cons, failed]
  rfl

end Term
