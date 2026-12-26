import EcmaArraySearchTyped

/- A total callback need only succeed for the actual value at a present
   index. The output and calls of map, and the short-circuiting answer of
   every, are related to indexed pointwise transformations. -/
namespace ECMA.Arrays.Methods
open Primitive

variable {α β ε : Type}

private theorem map_suffix_total (p : Callback Unit ε α β) (xs : List α) (f : Nat → α → β)
    (total : ∀ i x, xs[i]? = some x → p () (call xs i x) = ⟨(), .ok (f i x)⟩)
    (rest : List α) (i : Nat) (acc : List β) (suffix : xs.drop i = rest) :
    (walk (collect p (fun _ => List.cons)) xs () acc i rest).map List.reverse =
      ⟨⟨(), .ok (acc.reverse ++ (rest.zipIdx i).map fun e => f e.2 e.1)⟩,
        List.range' i rest.length⟩ := by
  induction rest generalizing i acc with
  | nil => simp [walk, Trace.map, Except.map]
  | cons x rest ih =>
    have read : xs[i]? = some x := by simp [← List.head?_drop, suffix]
    have tail : xs.drop (i + 1) = rest := by rw [← List.drop_drop, suffix]; rfl
    rw [walk, collect, total i x read, List.zipIdx_cons]
    change (Trace.map List.reverse
      (walk (collect p (fun _ => List.cons)) xs () (f i x :: acc) (i + 1) rest)).record i = _
    rw [ih _ _ tail]
    simp [Trace.record, List.range']

theorem map_total (p : Callback Unit ε α β) (xs : List α) (f : Nat → α → β)
    (total : ∀ i x, xs[i]? = some x → p () (call xs i x) = ⟨(), .ok (f i x)⟩) :
    map p () xs = ⟨⟨(), .ok (xs.mapIdx f)⟩, List.range' 0 xs.length⟩ := by
  rw [List.mapIdx_eq_zipIdx_map]
  exact map_suffix_total p xs f total xs 0 [] rfl

private theorem every_suffix_total (p : Predicate Unit ε α) (xs : List α) (f : Nat → α → Bool)
    (total : ∀ i x, xs[i]? = some x → p () (call xs i x) = ⟨(), .ok (.bool (f i x))⟩)
    (entries : List (α × Nat)) (orig : entries ⊆ xs.zipIdx) :
    (scan false p xs () entries).result.map Option.isNone =
      .ok (entries.all fun e => f e.2 e.1) := by
  induction entries with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨x, i⟩ := head
    have read : xs[i]? = some x :=
      List.mem_zipIdx_iff_getElem?.mp (orig List.mem_cons_self)
    rw [scan, total i x read, List.all_cons]
    cases f i x with
    | false => rfl
    | true => exact ih (fun _ h => orig (List.mem_cons_of_mem _ h))

theorem every_total (p : Predicate Unit ε α) (xs : List α) (f : Nat → α → Bool)
    (total : ∀ i x, xs[i]? = some x → p () (call xs i x) = ⟨(), .ok (.bool (f i x))⟩) :
    (every p () xs).result = .ok (xs.zipIdx.all fun e => f e.2 e.1) :=
  every_suffix_total p xs f total xs.zipIdx (fun _ h => h)

theorem map_typed_total (p : Argument α → Term β) (xs : List α) (f : Nat → α → β)
    (total : ∀ i x, xs[i]? = some x → (p (call xs i x)).execute = .ok (f i x)) :
    (Term.mapIndexed (fun x i => p (call xs i x)) xs).execute = .ok (xs.mapIdx f) := by
  rw [← map_typed]
  have agree := map_total (typedCallback p) xs f (by
    intro i x read
    rw [typedCallback, total i x read])
  rw [agree]

theorem every_typed_total (p : Argument α → Term Bool) (xs : List α) (f : Nat → α → Bool)
    (total : ∀ i x, xs[i]? = some x → (p (call xs i x)).execute = .ok (f i x)) :
    (Term.everyIndexed (fun x i => p (call xs i x)) xs).execute =
      .ok (xs.zipIdx.all fun e => f e.2 e.1) := by
  rw [← every_typed]
  apply every_total
  intro i x read
  rw [typedPredicate, total i x read]
  rfl

end ECMA.Arrays.Methods
