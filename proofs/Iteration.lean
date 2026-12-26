import Effects
import Judgment
import Reduce
import Locate
import Indexed

/- These equations commute with the standard Except traversals. In
   particular, an early fault cannot be replaced by a later callback fault. -/
namespace Outcome
variable {α β : Type}

theorem observe_fold (step : α → β → Outcome α) (s : α) (xs : List β) :
    (fold step s xs).observe = xs.foldlM (fun a x => (step a x).observe) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [fold, observe_bind, List.foldlM_cons]
    simp only [ih]
    rfl

theorem observe_every (p : α → Outcome Bool) (xs : List α) :
    (every p xs).observe = xs.allM (fun x => (p x).observe) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [every, andThen, observe_branch, List.allM_cons, ih]
    rfl

theorem observe_someIn (p : α → Outcome Bool) (xs : List α) :
    (someIn p xs).observe = xs.anyM (fun x => (p x).observe) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [someIn, orElse, observe_branch, List.anyM_cons, ih]
    rfl

theorem observe_mapList (f : α → Outcome β) (xs : List α) :
    (mapList f xs).observe = xs.mapM (fun x => (f x).observe) := by
  unfold mapList
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [collect, observe_binary, List.mapM_cons, ih]
    cases (f x).observe <;> cases xs.mapM (fun x => (f x).observe) <;> rfl

theorem observe_filterList (p : α → Outcome Bool) (xs : List α) :
    (filterList p xs).observe =
      xs.filterMapM (fun x => (p x).observe.map (fun b => if b then some x else none)) := by
  unfold filterList
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [collect, observe_binary, List.filterMapM_cons, ih]
    cases (p x).observe with
    | error => rfl
    | ok b =>
      cases b <;> cases xs.filterMapM
        (fun x => (p x).observe.map (fun v => if v then some x else none)) <;> rfl

theorem observe_locate_cons (p : α → Outcome Bool) (x : α) (xs : List α) :
    (locate p (x :: xs)).observe = (p x).observe.bind fun b =>
      if b then .ok (some (0, x)) else (locate p xs).observe.map (Option.map Locate.next) := by
  cases ho : (p x).ok <;> cases hv : (p x).value <;> cases hs : (someIn p xs).ok <;>
    simp [locate, observe, someIn, ho, hv, hs, Locate.first, Except.bind, Except.map]

end Outcome

namespace Term
variable {α β : Type}

theorem execute_fold (step : α → β → Term α) (s : α) (xs : List β) :
    (fold step s xs).execute = xs.foldlM (fun a x => (step a x).execute) s :=
  Outcome.observe_fold _ _ _

theorem execute_reduce (step : α → β → Term α) (s : α) (xs : List β) :
    (reduce step s xs).execute = xs.foldlM (fun a x => (step a x).execute) s :=
  Outcome.observe_fold _ _ _

theorem execute_every (p : α → Term Bool) (xs : List α) :
    (every p xs).execute = xs.allM (fun x => (p x).execute) :=
  Outcome.observe_every _ _

theorem execute_someIn (p : α → Term Bool) (xs : List α) :
    (someIn p xs).execute = xs.anyM (fun x => (p x).execute) :=
  Outcome.observe_someIn _ _

theorem execute_everyIndexed (p : α → Nat → Term Bool) (xs : List α) :
    (everyIndexed p xs).execute = xs.zipIdx.allM (fun x => (p x.1 x.2).execute) :=
  Outcome.observe_every _ _

theorem execute_map (f : α → Term β) (xs : List α) :
    (mapList f xs).execute = xs.mapM (fun x => (f x).execute) :=
  Outcome.observe_mapList _ _

theorem execute_filter (p : α → Term Bool) (xs : List α) :
    (filterList p xs).execute =
      xs.filterMapM (fun x => (p x).execute.map (fun b => if b then some x else none)) :=
  Outcome.observe_filterList _ _

theorem execute_locate (p : α → Term Bool) (x : α) (xs : List α) :
    (locate p (x :: xs)).execute = (p x).execute.bind fun b =>
      if b then .ok (some (0, x)) else (locate p xs).execute.map (Option.map Locate.next) :=
  Outcome.observe_locate_cons _ _ _

theorem execute_dispatch (key : Term (List UInt16)) (arms : List (List UInt16 × Term α))
    (fallback : Term α) :
    (dispatch key arms fallback).execute = key.execute.bind (fun k =>
      (((arms.find? (fun arm => k == arm.1)).map Prod.snd).getD fallback).execute) := by
  simp only [execute, dispatch, Outcome.dispatch, Outcome.observe_bind, Outcome.first_match]
  congr 1
  funext k
  simp only [List.find?_map, Function.comp_def, Option.map_map]
  cases arms.find? (fun arm => k == arm.1) <;> rfl

end Term

namespace Term
variable {α β : Type}

theorem execute_fold_cons (step : α → β → Term α) (s : α) (x : β) (xs : List β) :
    (fold step s (x :: xs)).execute =
      (step s x).execute.bind (fun a => (fold step a xs).execute) := by
  simp only [execute_fold, List.foldlM_cons]
  rfl

theorem execute_fold_append (step : α → β → Term α) (s : α) (xs ys : List β) :
    (fold step s (xs ++ ys)).execute =
      (fold step s xs).execute.bind (fun a => (fold step a ys).execute) := by
  simp only [execute_fold, List.foldlM_append]
  rfl

-- An actual failing callback is reached after a successful prefix, in the
-- state obtained by folding precisely that prefix. Its suffix is irrelevant.
theorem fold_error (step : α → β → Term α) (s : α) (xs : List β) (f : Fault) :
    (fold step s xs).execute = .error f ↔
      ∃ before x after a, xs = before ++ x :: after ∧
        (fold step s before).eval = some a ∧ (step a x).execute = .error f := by
  constructor
  · induction xs generalizing s with
    | nil => intro h; contradiction
    | cons x xs ih =>
      rw [execute_fold_cons]
      cases h : (step s x).execute with
      | error g =>
        intro e
        have eq : g = f := Except.error.inj e
        exact ⟨[], x, xs, s, rfl, rfl, eq ▸ h⟩
      | ok a =>
        intro e
        obtain ⟨before, y, after, b, hx, ok, fault⟩ := ih a e
        refine ⟨x :: before, y, after, b, by simp [hx], ?_, fault⟩
        rw [← execute_ok, execute_fold_cons, h]
        exact (execute_ok ..).mpr ok
  · rintro ⟨before, x, after, a, rfl, ok, fault⟩
    rw [execute_fold_append, (execute_ok ..).mpr ok]
    change (fold step a (x :: after)).execute = _
    rw [execute_fold_cons, fault]
    rfl

theorem reduce_error (step : α → β → Term α) (s : α) (xs : List β) (f : Fault) :
    (reduce step s xs).execute = .error f ↔
      ∃ before x after a, xs = before ++ x :: after ∧
        (reduce step s before).eval = some a ∧ (step a x).execute = .error f := by
  simp only [reduce_eq_fold, fold_error]

theorem search_error (stop : Bool) (p : α → Term Bool) (xs : List α) (f : Fault) :
    (if stop then someIn p xs else every p xs).execute = .error f ↔
      ∃ before x after, xs = before ++ x :: after ∧
        (∀ y ∈ before, (p y).eval = some (!stop)) ∧ (p x).execute = .error f := by
  have eq := Outcome.fault_iff_first stop (fun x => (p x).out) xs f
  simp only [execute, Outcome.observe_error, ← preserves]
  cases stop <;> exact eq

theorem locate_error (p : α → Term Bool) (xs : List α) (f : Fault) :
    (locate p xs).execute = .error f ↔
      ∃ before x after, xs = before ++ x :: after ∧
        (∀ y ∈ before, (p y).eval = some false) ∧ (p x).execute = .error f := by
  simp only [execute, Outcome.observe_error, ← preserves]
  exact Outcome.locate_fault _ _ _

end Term
