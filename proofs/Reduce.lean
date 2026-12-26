import Translation

/- An initialized native reduce supplies the callback with the accumulated
   state and the next element. A closed, two-parameter callback cannot
   observe the additional index and array arguments. -/
namespace Term
variable {α β : Type}

theorem ignore_index (f : α → β → Option α) (s : α) (xs : List β) (start : Nat) :
    (xs.zipIdx start).foldlM (fun a x => f a x.1) s = xs.foldlM f s := by
  induction xs generalizing s start with
  | nil => rfl
  | cons x xs ih =>
    rw [List.zipIdx_cons, List.foldlM_cons, List.foldlM_cons]
    simp only [ih]

def reduce (f : α → β → Term α) (s : α) (xs : List β) : Term α :=
  ⟨xs.zipIdx.foldlM (fun a e => (f a e.1).eval) s,
    Outcome.fold (fun a x => (f a x).out) s xs, by
      rw [Outcome.run_fold]
      simp only [preserves]
      exact (ignore_index (fun a x => (f a x).eval) s xs 0).symm⟩

theorem reduce_eq_fold (f : α → β → Term α) (s : α) (xs : List β) :
    reduce f s xs = fold f s xs := by
  simp only [reduce, fold, mk.injEq, and_true]
  exact ignore_index (fun a x => (f a x).eval) s xs 0

@[simp] theorem reduce_out (f : α → β → Term α) (s : α) (xs : List β) :
    (reduce f s xs).out = Outcome.fold (fun a x => (f a x).out) s xs := rfl

theorem reduce_empty (f : α → β → Term α) (s : α) : reduce f s [] = ret s := rfl

theorem reduce_chunks (f : α → β → Term α) (s : α) (xs ys : List β) :
    (reduce f s (xs ++ ys)).eval =
      (reduce f s xs).eval.bind (fun a => (reduce f a ys).eval) := by
  simp only [← preserves, reduce_out, Outcome.fold_append]

end Term
