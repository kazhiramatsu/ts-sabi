import EcmaArrayMethods
import IndexedReduction
import Iteration
import Effects

/- Compare the traversal machine to the existing typed terms. These
   theorems cover every typed callback including a failure at any index.
   In this instance the environment is immutable. A general external
   state remains available in the operational rules. -/
namespace ECMA.Arrays.Methods
open Primitive

variable {α β : Type}

def typedCallback (f : Argument α → Term β) : Callback Unit Fault α β :=
  fun _ arg => ⟨(), (f arg).execute⟩

def typedPredicate (p : Argument α → Term Bool) : Callback Unit Fault α Value :=
  fun _ arg => ⟨(), (p arg).execute.map Value.bool⟩

def typedReducer (f : β → Argument α → Term β) : Reducer Unit Fault α β :=
  fun _ acc arg => ⟨(), (f acc arg).execute⟩

private theorem reduce_suffix (step : β → Argument α → Term β) (xs rest : List α)
    (acc : β) (i : Nat) :
    (walk (typedReducer step) xs () acc i rest).result =
      (Term.reduceFrom (fun a x n => step a (call xs n x)) i acc rest).execute := by
  induction rest generalizing i acc with
  | nil => rfl
  | cons x rest ih =>
    rw [Term.reduceFrom_cons, walk, typedReducer]
    cases h : (step acc (call xs i x)).execute with
    | error e => rfl
    | ok b => exact ih b _

theorem reduce_typed (step : β → Argument α → Term β) (xs : List α) (acc : β) :
    (reduce (typedReducer step) () acc xs).result =
      (Term.reduceIndexed (fun a x i => step a (call xs i x)) acc xs).execute :=
  reduce_suffix ..

private theorem map_cons (f : α → Term β) (x : α) (xs : List α) :
    (Term.mapList f (x :: xs)).execute = (f x).execute.bind fun y =>
      (Term.mapList f xs).execute.map (List.cons y) := by
  rw [Term.execute_map, Term.execute_map, List.mapM_cons]
  cases (f x).execute <;> cases xs.mapM (fun y => (f y).execute) <;> rfl

private def mapped (f : Argument α → Term β) (xs : List α) (e : α × Nat) :=
  f (call xs e.2 e.1)

private theorem map_suffix (f : Argument α → Term β) (xs rest : List α)
    (acc : List β) (i : Nat) :
    (walk (collect (typedCallback f) (fun _ => List.cons)) xs () acc i rest).result.map List.reverse =
      (Term.mapList (mapped f xs) (rest.zipIdx i)).execute.map (acc.reverse ++ ·) := by
  induction rest generalizing i acc with
  | nil =>
    change Except.ok acc.reverse = Except.ok (acc.reverse ++ ([] : List β))
    rw [List.append_nil]
  | cons x rest ih =>
    rw [walk, collect, typedCallback, List.zipIdx_cons, map_cons, mapped]
    cases h : (f (call xs i x)).execute with
    | error e => rfl
    | ok b =>
      change (walk _ xs () (b :: acc) (i + 1) rest).result.map List.reverse = _
      rw [ih]
      cases (Term.mapList (mapped f xs) (rest.zipIdx (i + 1))).execute <;>
        simp [Except.bind, Except.map]

theorem map_typed (f : Argument α → Term β) (xs : List α) :
    (map (typedCallback f) () xs).result =
      (Term.mapIndexed (fun x i => f (call xs i x)) xs).execute := by
  change (walk _ xs () [] 0 xs).result.map List.reverse = _
  rw [map_suffix]
  unfold Term.mapIndexed
  change (Term.mapList (mapped f xs) _).execute.map _ = (Term.mapList (mapped f xs) _).execute
  cases (Term.mapList (mapped f xs) xs.zipIdx).execute <;> rfl

private theorem filter_cons (p : α → Term Bool) (x : α) (xs : List α) :
    (Term.filterList p (x :: xs)).execute = (p x).execute.bind fun keep =>
      (Term.filterList p xs).execute.map (fun rest => if keep then x :: rest else rest) := by
  rw [Term.execute_filter, Term.execute_filter, List.filterMapM_cons]
  cases (p x).execute with
  | error => rfl
  | ok b =>
    cases b <;> cases xs.filterMapM (fun y => (p y).execute.map
      (fun yes => if yes then some y else none)) <;> rfl

private theorem filter_suffix (p : Argument α → Term Bool) (xs rest : List α)
    (acc : List α) (i : Nat) :
    (walk (collect (typedPredicate p) (fun x v a => if truthy v then x :: a else a))
      xs () acc i rest).result.map List.reverse =
      (Term.filterList (mapped p xs) (rest.zipIdx i)).execute.map
        (fun ys => acc.reverse ++ ys.map Prod.fst) := by
  induction rest generalizing i acc with
  | nil =>
    change Except.ok acc.reverse = Except.ok (acc.reverse ++ ([] : List α))
    rw [List.append_nil]
  | cons x rest ih =>
    rw [walk, collect, typedPredicate, List.zipIdx_cons, filter_cons, mapped]
    cases (p (call xs i x)).execute with
    | error => rfl
    | ok b =>
      change (walk _ xs () (if b then x :: acc else acc) (i + 1) rest).result.map List.reverse = _
      rw [ih]
      cases (Term.filterList (mapped p xs) (rest.zipIdx (i + 1))).execute <;>
        cases b <;> simp [Except.bind, Except.map]

theorem filter_typed (p : Argument α → Term Bool) (xs : List α) :
    (filter (typedPredicate p) () xs).result =
      (Term.filterIndexed (fun x i => p (call xs i x)) xs).execute := by
  change (walk _ xs () [] 0 xs).result.map List.reverse = _
  rw [filter_suffix, Term.filterIndexed, Term.execute_unary]
  change (Term.filterList (mapped p xs) _).execute.map _ = (Term.filterList (mapped p xs) _).execute.map _
  cases (Term.filterList (mapped p xs) xs.zipIdx).execute <;> rfl

end ECMA.Arrays.Methods
