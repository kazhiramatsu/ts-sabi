import IndexLoop

/- An if statement in a loop can leave the accumulator unchanged. When
   the condition only depends on the element and always returns a
   Boolean, skipping elements is equivalent to filtering first. Preserve
   evaluation order and the precise first fault of the selected updates. -/
namespace Term
variable {α β : Type}

def guarded (keep : β → Term Bool) (step : α → β → Term α) (s : α) (x : β) :=
  branch (keep x) (step s x) (ret s)

theorem guarded_skip (keep : β → Term Bool) (step : α → β → Term α) (s : α) (x : β)
    (skip : (keep x).execute = .ok false) :
    (guarded keep step s x).execute = .ok s := by
  rw [guarded, execute_branch, skip]
  rfl

theorem guarded_update (keep : β → Term Bool) (step : α → β → Term α) (s : α) (x : β)
    (take : (keep x).execute = .ok true) :
    (guarded keep step s x).execute = (step s x).execute := by
  rw [guarded, execute_branch, take]
  rfl

theorem guarded_error (keep : β → Term Bool) (step : α → β → Term α)
    (s : α) (x : β) (f : Fault) :
    (guarded keep step s x).execute = .error f ↔
      (keep x).execute = .error f ∨ (keep x).execute = .ok true ∧ (step s x).execute = .error f := by
  rw [guarded, execute_branch, execute_ret]
  cases (keep x).execute with
  | error g => simp [Except.bind]
  | ok b => cases b <;> simp [Except.bind]

theorem guarded_fold (keep : β → Term Bool) (step : α → β → Term α) (s : α) (xs : List β)
    (safe : ∀ x ∈ xs, (keep x).out.ok = true) :
    (fold (guarded keep step) s xs).execute =
      (fold step s (xs.filter (fun x => (keep x).out.value))).execute := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have ok : (keep x).execute = .ok (keep x).out.value := by
      rw [execute, Outcome.observe, ite_eq_left (safe x List.mem_cons_self)]
    have tail := fun y (h : y ∈ xs) => safe y (List.mem_cons_of_mem x h)
    rw [execute_fold_cons, List.filter_cons]
    cases h : (keep x).out.value with
    | false =>
      rw [guarded_skip keep step s x (h ▸ ok)]
      exact ih _ tail
    | true =>
      rw [guarded_update keep step s x (h ▸ ok), ite_eq_left rfl, execute_fold_cons]
      simp only [fun a => ih a tail]

theorem loop_filter (keep : β → Term Bool) (step : α → β → Term α) (s : α) (xs : List β)
    (valid : xs.length < NativeArray.limit) (safe : ∀ x ∈ xs, (keep x).out.ok = true) :
    IndexLoop.run IndexLoop.number xs (guarded keep step) (xs.length + 1)
      (IndexLoop.number.encode 0) s =
    some (bind (filterList keep xs) (fold step s)).execute := by
  have selected : (filterList keep xs).execute = .ok (xs.filter fun x => (keep x).out.value) := by
    rw [execute, Outcome.observe_ok, filterList_out, Outcome.filterList_iff]
    exact ⟨safe, rfl⟩
  rw [IndexLoop.equivalent _ _ xs valid, guarded_fold keep step s xs safe, execute_bind, selected]
  rfl

end Term
