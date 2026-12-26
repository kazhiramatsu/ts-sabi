import Transform

/- Optimizing a pipeline of pure callbacks. The order of calls changes
   when combining traversals. Result equality and first fault equality
   therefore need separate statements. -/
namespace Outcome
variable {α β γ : Type}

theorem map_composition (f : α → Outcome β) (g : β → Outcome γ) (xs : List α) :
    (bind (mapList f xs) (mapList g)).run =
      (mapList (fun x => bind (f x) g) xs).run := by
  simp [run, List.map_map, Function.comp_def, forall_and]

theorem filter_composition (p q : α → Outcome Bool) (xs : List α) :
    (bind (filterList p xs) (filterList q)).run =
      (filterList (fun x => andThen (p x) (q x)) xs).run := by
  have cond (a b : Bool) : (if a then b else false) = (a && b) := by cases a <;> rfl
  simp [run, List.filter_filter, cond, Bool.and_comm, forall_and]

theorem map_first_fault (f : α → Outcome β) (g : β → Outcome γ) (xs : List α)
    (ok : ∀ x ∈ xs, (f x).ok = true) :
    (bind (mapList f xs) (mapList g)).failure =
      (mapList (fun x => bind (f x) g) xs).failure := by
  rw [failure_bind, ite_eq_left (by simpa using ok), mapList_value]
  unfold mapList
  rw [collect_fault, collect_fault, List.findSome?_map]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ok
    simp only [List.findSome?_cons, Function.comp_apply, failure_bind, ok.1, ↓reduceIte, ih ok.2]

theorem filter_first_fault (p q : α → Outcome Bool) (xs : List α)
    (ok : ∀ x ∈ xs, (p x).ok = true) :
    (bind (filterList p xs) (filterList q)).failure =
      (filterList (fun x => andThen (p x) (q x)) xs).failure := by
  rw [failure_bind, ite_eq_left (by simpa using ok), filterList_value]
  unfold filterList
  rw [collect_fault, collect_fault]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ok
    cases h : (p x).value <;>
      simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, List.findSome?_cons,
        andThen, failure_branch, ok.1, ih ok.2] <;> rfl

theorem first_fault_can_change :
    ∃ f g : Bool → Outcome Bool,
      (bind (mapList f [false, true]) (mapList g)).failure = some .divisor ∧
      (mapList (fun x => bind (f x) g) [false, true]).failure = some .bounds := by
  exact ⟨fun b => if b then ⟨false, false, .divisor⟩ else ret false,
         fun _ => ⟨false, false, .bounds⟩, rfl, rfl⟩

end Outcome
