import EcmaArrayMethodsTyped

/- Specialize the operational callbacks to closed, pure functions of one
   item or of the accumulator and item. Each stage finishes its full
   traversal before the next one begins. -/
namespace ECMA.Arrays.Methods
open Primitive

variable {α β : Type}

def unary (f : α → β) : Callback Unit Error α β :=
  fun _ arg => ⟨(), .ok (f arg.item)⟩

def keep (f : α → Bool) : Callback Unit Error α Value := unary (Value.bool ∘ f)

def binary (f : β → α → β) : Reducer Unit Error α β :=
  fun _ a arg => ⟨(), .ok (f a arg.item)⟩

private theorem walk_total (xs : List α) (op : β → α → β)
    (f : Reducer Unit Error α β)
    (agrees : ∀ a i x, f () a (call xs i x) = ⟨(), .ok (op a x)⟩)
    (rest : List α) (a : β) (i : Nat) :
    walk f xs () a i rest = ⟨⟨(), .ok (rest.foldl op a)⟩, List.range' i rest.length⟩ := by
  induction rest generalizing i a with
  | nil => rfl
  | cons x rest ih =>
    rw [walk, agrees]
    simp only [ih]
    rfl

private theorem fold_filter (f : α → Bool) (acc xs : List α) :
    (xs.foldl (fun a x => if f x then x :: a else a) acc).reverse =
      acc.reverse ++ xs.filter f := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih]; cases h : f x <;> simp [h]

theorem map_pure (f : α → β) (xs : List α) :
    map (unary f) () xs = ⟨⟨(), .ok (xs.map f)⟩, List.range' 0 xs.length⟩ := by
  unfold map reduce
  rw [walk_total xs (fun a x => f x :: a) _ (by intro a i x; rfl)]
  simp [Trace.map, Except.map]

theorem filter_pure (f : α → Bool) (xs : List α) :
    filter (keep f) () xs = ⟨⟨(), .ok (xs.filter f)⟩, List.range' 0 xs.length⟩ := by
  unfold filter reduce
  rw [walk_total xs (fun a x => if f x then x :: a else a) _ (by intro a i x; rfl)]
  simp [Trace.map, Except.map, fold_filter]

theorem reduce_pure (f : β → α → β) (initial : β) (xs : List α) :
    reduce (binary f) () initial xs = ⟨⟨(), .ok (xs.foldl f initial)⟩, List.range' 0 xs.length⟩ :=
  walk_total xs f _ (fun _ _ _ => rfl) xs initial 0

theorem reduceUnseeded_pure (f : α → α → α) (first : α) (rest : List α) :
    reduceUnseeded (binary f) () (first :: rest) =
      ⟨⟨(), .ok (rest.foldl f first)⟩, List.range' 1 rest.length⟩ :=
  walk_total _ f _ (fun _ _ _ => rfl) rest first 1

end ECMA.Arrays.Methods
