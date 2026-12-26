import Translation

/- The index argument to native Array.every is the exact nonnegative
   integer position on a dense array. IndexNumber relates the position
   to its binary64 representation, BigInt conversion and bracket key. -/
namespace Outcome

variable {α : Type}

def everyIndexed (p : α → Nat → Outcome Bool) (xs : List α) :=
  every (fun e => p e.1 e.2) xs.zipIdx

theorem forall_zip (xs : List α) (p : α → Nat → Prop) :
    (∀ e ∈ xs.zipIdx, p e.1 e.2) ↔ ∀ i (h : i < xs.length), p xs[i] i := by
  constructor
  · intro all i hi
    exact all (xs[i], i) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi))
  · rintro all ⟨x, i⟩ h
    have hx : xs[i]? = some x := List.mem_zipIdx_iff_getElem?.mp h
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    exact all i hi

theorem everyIndexed_iff (p : α → Nat → Outcome Bool) (xs : List α) :
    (everyIndexed p xs).run = some true ↔
      ∀ i (h : i < xs.length), (p xs[i] i).run = some true := by
  rw [everyIndexed, every_iff]
  exact forall_zip xs (fun x i => (p x i).run = some true)

@[simp] theorem everyIndexed_value (p : α → Nat → Outcome Bool) (xs : List α) :
    (everyIndexed p xs).value = true ↔
      ∀ i (h : i < xs.length), (p xs[i] i).value = true := by
  rw [everyIndexed, every_value, List.all_eq_true]
  exact forall_zip xs (fun x i => (p x i).value = true)

theorem every_ok_on (p : α → Outcome Bool) (xs : List α)
    (ok : ∀ e ∈ xs, (p e).ok = true) : (every p xs).ok = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ok
    simp [every, ok.1, ih ok.2]

@[simp] theorem everyIndexed_ok (p : α → Nat → Outcome Bool) (xs : List α)
    (ok : ∀ i (h : i < xs.length), (p xs[i] i).ok = true) :
    (everyIndexed p xs).ok = true :=
  every_ok_on _ _ ((forall_zip xs (fun x i => (p x i).ok = true)).mpr ok)

end Outcome

namespace Term

def everyIndexed (p : α → Nat → Term Bool) (xs : List α) : Term Bool :=
  ⟨xs.zipIdx.allM (fun e => (p e.1 e.2).eval),
   Outcome.everyIndexed (fun x i => (p x i).out) xs, by
    simp only [Outcome.everyIndexed, Outcome.run_every, preserves]⟩

@[simp] theorem everyIndexed_out (p : α → Nat → Term Bool) (xs : List α) :
    (everyIndexed p xs).out = Outcome.everyIndexed (fun x i => (p x i).out) xs := rfl

end Term
