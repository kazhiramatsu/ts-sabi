import Indexed
import Transform
import Locate
import Execution

/- The dense array traversal pairs each element with its original
   zero-based index before evaluating callbacks. Filtering never
   renumbers the elements being tested. -/
namespace Outcome
variable {α β : Type}

def mapIndexed (f : α → Nat → Outcome β) (xs : List α) :=
  mapList (fun e => f e.1 e.2) xs.zipIdx

def filterIndexed (p : α → Nat → Outcome Bool) (xs : List α) :=
  unary (filterList (fun e => p e.1 e.2) xs.zipIdx) (List.map Prod.fst)

@[simp] theorem mapIndexed_ok (f : α → Nat → Outcome β) (xs : List α) :
    (mapIndexed f xs).ok = true ↔ ∀ i (hi : i < xs.length), (f xs[i] i).ok = true := by
  rw [mapIndexed, mapList_ok, List.all_eq_true]
  exact forall_zip xs (fun x i => (f x i).ok = true)

@[simp] theorem filterIndexed_ok (p : α → Nat → Outcome Bool) (xs : List α) :
    (filterIndexed p xs).ok = true ↔ ∀ i (hi : i < xs.length), (p xs[i] i).ok = true := by
  simp only [filterIndexed, unary, bind, ret, Bool.and_true, filterList_ok, List.all_eq_true]
  exact forall_zip xs (fun x i => (p x i).ok = true)

@[simp] theorem mapIndexed_value (f : α → Nat → Outcome β) (xs : List α) :
    (mapIndexed f xs).value = xs.zipIdx.map (fun e => (f e.1 e.2).value) :=
  mapList_value _ _

@[simp] theorem filterIndexed_value (p : α → Nat → Outcome Bool) (xs : List α) :
    (filterIndexed p xs).value =
      (xs.zipIdx.filter (fun e => (p e.1 e.2).value)).map Prod.fst := by
  simp [filterIndexed]

theorem filterIndexed_order (p : α → Nat → Outcome Bool) (xs : List α) :
    (filterIndexed p xs).value.Sublist xs := by
  rw [filterIndexed_value]
  simpa only [List.zipIdx_map_fst] using
    List.Sublist.map Prod.fst (List.filter_sublist (l := xs.zipIdx)
      (p := fun e => (p e.1 e.2).value))

theorem mapIndexed_positions (f : α → Nat → Outcome β) (xs : List α) (ys : List β)
    (h : (mapIndexed f xs).run = some ys) :
    ys.length = xs.length ∧ ∀ i, ys[i]? = xs[i]?.bind (fun x => (f x i).run) := by
  obtain ⟨len, positions⟩ := mapList_positions (f := fun e : α × Nat => f e.1 e.2)
    (xs := xs.zipIdx) h
  refine ⟨by simpa only [List.length_zipIdx] using len, ?_⟩
  intro i
  rw [positions, List.getElem?_zipIdx]
  cases xs[i]? <;> simp

end Outcome

namespace Term
variable {α β : Type}

def mapIndexed (f : α → Nat → Term β) (xs : List α) :=
  mapList (fun e => f e.1 e.2) xs.zipIdx

def filterIndexed (p : α → Nat → Term Bool) (xs : List α) :=
  unary (filterList (fun e => p e.1 e.2) xs.zipIdx) (List.map Prod.fst)

@[simp] theorem mapIndexed_out (f : α → Nat → Term β) (xs : List α) :
    (mapIndexed f xs).out = Outcome.mapIndexed (fun x i => (f x i).out) xs := rfl

@[simp] theorem filterIndexed_out (p : α → Nat → Term Bool) (xs : List α) :
    (filterIndexed p xs).out = Outcome.filterIndexed (fun x i => (p x i).out) xs := rfl

@[simp] def someIndexed (p : α → Nat → Term Bool) (xs : List α) :=
  someIn (fun e => p e.1 e.2) xs.zipIdx

@[simp] def findIndexed (p : α → Nat → Term Bool) (xs : List α) :=
  unary (findItem (fun e => p e.1 e.2) xs.zipIdx) (Option.map Prod.fst)

@[simp] def findIndexWithIndex (p : α → Nat → Term Bool) (xs : List α) :=
  findIndex (fun e => p e.1 e.2) xs.zipIdx

end Term


namespace Outcome

-- Orient symmetric tests the same way under filter and search lambdas.
-- Only lawful element equality is covered, excluding JSNumber.eq on NaN.
theorem symmetric_beq {α : Type} [BEq α] [LawfulBEq α] (x y : α) : (x == y) = (y == x) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact eq_comm

theorem all_positions {α : Type} (p : α → Nat → Outcome Bool) (xs : List α) :
    (everyIndexed p xs).value = xs.zipIdx.all (fun x => (p x.1 x.2).value) :=
  every_value _ _

end Outcome
