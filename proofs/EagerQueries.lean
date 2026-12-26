import Decision
import Execution

/- The first traversal runs to completion before some or every starts.
   It is safe to interleave the two traversals if the first callback
   succeeds on every element. The query predicate can still fail. -/
namespace Outcome
variable {α β γ : Type}

def query (stop : Bool) (p : α → Outcome Bool) (xs : List α) :=
  if stop then someIn p xs else every p xs

theorem bind_success (x : Outcome α) (f : α → Outcome β) (ok : x.ok = true) :
    bind x f = f x.value := by
  simp [ok]

theorem map_query (stop : Bool) (f : α → Outcome β) (q : β → Outcome Bool)
    (xs : List α) (safe : ∀ x ∈ xs, (f x).ok = true) :
    bind (mapList f xs) (query stop q) =
      query stop (fun x => bind (f x) q) xs := by
  rw [bind_success _ _ (by simpa using safe), mapList_value]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at safe
    specialize ih safe.2
    cases stop <;>
      simp only [query, Bool.false_eq_true, ite_false, ite_true, List.map_cons, every,
        someIn, bind_success _ _ safe.1] at * <;> rw [ih]

theorem filter_query (stop : Bool) (p q : α → Outcome Bool)
    (xs : List α) (safe : ∀ x ∈ xs, (p x).ok = true) :
    bind (filterList p xs) (query stop q) =
      query stop (fun x => bind (p x) fun b => if b then q x else ret (!stop)) xs := by
  rw [bind_success _ _ (by simpa using safe), filterList_value]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at safe
    specialize ih safe.2
    cases stop <;> cases test : (p x).value <;>
      simp only [query, Bool.false_eq_true, ite_false, ite_true, List.filter_cons, every,
        someIn, bind_success _ _ safe.1, test] at ih ⊢ <;> rw [ih] <;> rfl

theorem query_decided (stop : Bool) (q : α → Outcome Bool) (x : α) (xs : List α)
    (first : (q x).observe = .ok stop) :
    (query stop q (x :: xs)).observe = .ok stop := by
  cases stop <;> simp only [query, Bool.false_eq_true, ite_false, ite_true, every, someIn,
    andThen, orElse, observe_branch, first] <;> rfl

-- Even a consumer that ignores the rest of the array cannot hide a
-- callback error in the suffix. The proof applies to either traversal.
theorem collect_late_fault (f : α → Outcome β) (push : α → β → List γ → List γ)
    (x : α) (xs : List α) (v : β) (e : Fault)
    (first : (f x).observe = .ok v) (late : xs.findSome? (fun a => (f a).failure) = some e)
    (consumer : List γ → Outcome Bool) :
    (bind (collect f push (x :: xs)) consumer).observe = .error e := by
  have failed : (collect f push xs).observe = .error e :=
    (observe_error _ _).mpr ((collect_fault ..).trans late)
  rw [observe_bind, collect, observe_binary, first, failed]
  rfl

theorem map_query_difference (stop : Bool) (f : α → Outcome β) (q : β → Outcome Bool)
    (x : α) (xs : List α) (v : β) (e : Fault)
    (first : (f x).observe = .ok v) (hit : (q v).observe = .ok stop)
    (late : xs.findSome? (fun a => (f a).failure) = some e) :
    (bind (mapList f (x :: xs)) (query stop q)).observe = .error e ∧
      (query stop (fun a => bind (f a) q) (x :: xs)).observe = .ok stop := by
  refine ⟨collect_late_fault f (fun _ => List.cons) x xs v e first late _, ?_⟩
  apply query_decided
  rw [observe_bind, first]
  exact hit

theorem filter_query_difference (stop : Bool) (p q : α → Outcome Bool)
    (x : α) (xs : List α) (e : Fault)
    (kept : (p x).observe = .ok true) (hit : (q x).observe = .ok stop)
    (late : xs.findSome? (fun a => (p a).failure) = some e) :
    (bind (filterList p (x :: xs)) (query stop q)).observe = .error e ∧
      (query stop (fun a => bind (p a) fun b => if b then q a else ret (!stop))
        (x :: xs)).observe = .ok stop := by
  refine ⟨collect_late_fault p (fun y b ys => if b then y :: ys else ys) x xs true e kept late _, ?_⟩
  apply query_decided
  rw [observe_bind, kept]
  exact hit

end Outcome
