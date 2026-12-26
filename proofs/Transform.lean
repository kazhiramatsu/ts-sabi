import Translation

/- Array.map and Array.filter with eager left-to-right callbacks on dense
   immutable input. The two methods share their fault behavior. -/
namespace Outcome
variable {α β γ : Type}

def collect (step : α → Outcome β) (push : α → β → List γ → List γ) :
    List α → Outcome (List γ)
  | [] => ret []
  | x :: xs => binary (step x) (collect step push xs) (push x)

theorem collect_ok (f : α → Outcome β) (push : α → β → List γ → List γ) (xs : List α) :
    (collect f push xs).ok = xs.all (fun x => (f x).ok) := by
  induction xs <;> simp_all [collect]

theorem collect_fault (f : α → Outcome β) (push : α → β → List γ → List γ) (xs : List α) :
    (collect f push xs).failure = xs.findSome? (fun x => (f x).failure) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : (f x).ok <;> simp [collect, failure, h] at ih ⊢
    cases hk : (collect f push xs).ok <;> simp [hk] at ih ⊢ <;> exact ih

def mapList (f : α → Outcome β) := collect f fun _ => List.cons
def filterList (p : α → Outcome Bool) := collect p fun x b rest => if b then x :: rest else rest

theorem run_mapList (f : α → Outcome β) (xs : List α) :
    (mapList f xs).run = xs.mapM (fun x => (f x).run) := by
  unfold mapList
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [collect, run_binary, List.mapM_cons, ih]
    cases (f x).run <;> cases xs.mapM (fun x => (f x).run) <;> rfl

theorem run_filterList (p : α → Outcome Bool) (xs : List α) :
    (filterList p xs).run =
      xs.filterMapM (fun x => (p x).run.map (fun b => if b then some x else none)) := by
  unfold filterList
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [collect, run_binary, List.filterMapM_cons, ih]
    cases (p x).run with
    | none => rfl
    | some b =>
      cases b <;> cases xs.filterMapM
        (fun x => (p x).run.map (fun v => if v then some x else none)) <;> rfl

@[simp] theorem mapList_ok (f : α → Outcome β) (xs : List α) :
    (mapList f xs).ok = xs.all (fun x => (f x).ok) := collect_ok ..

@[simp] theorem filterList_ok (p : α → Outcome Bool) (xs : List α) :
    (filterList p xs).ok = xs.all (fun x => (p x).ok) := collect_ok ..

@[simp] theorem mapList_value (f : α → Outcome β) (xs : List α) :
    (mapList f xs).value = xs.map (fun x => (f x).value) := by
  unfold mapList
  induction xs <;> simp_all [collect]

@[simp] theorem filterList_value (p : α → Outcome Bool) (xs : List α) :
    (filterList p xs).value = xs.filter (fun x => (p x).value) := by
  unfold filterList
  induction xs <;> simp_all [collect, List.filter_cons]

end Outcome

namespace Outcome
variable {α β : Type}

theorem mapList_iff (f : α → Outcome β) (xs : List α) (ys : List β) :
    (mapList f xs).run = some ys ↔
      (∀ x ∈ xs, (f x).ok = true) ∧ xs.map (fun x => (f x).value) = ys := by
  simp [run]

theorem filterList_iff (p : α → Outcome Bool) (xs ys : List α) :
    (filterList p xs).run = some ys ↔
      (∀ x ∈ xs, (p x).ok = true) ∧ xs.filter (fun x => (p x).value) = ys := by
  simp [run]

theorem mapList_positions {f : α → Outcome β} {xs : List α} {ys : List β}
    (h : (mapList f xs).run = some ys) :
    ys.length = xs.length ∧ ∀ i : Nat, ys[i]? = xs[i]?.bind (fun x => (f x).run) := by
  obtain ⟨ok, rfl⟩ := (mapList_iff ..).mp h
  refine ⟨List.length_map _, ?_⟩
  intro i
  rw [List.getElem?_map]
  cases hi : xs[i]? with
  | none => rfl
  | some a => simp [run, ok _ (List.mem_of_getElem? hi)]

theorem filterList_order {p : α → Outcome Bool} {xs ys : List α}
    (h : (filterList p xs).run = some ys) :
    ys.Sublist xs ∧ ys.length ≤ xs.length ∧ ∀ a, a ∈ ys ↔ a ∈ xs ∧ (p a).run = some true := by
  obtain ⟨ok, rfl⟩ := (filterList_iff ..).mp h
  clear h
  refine ⟨List.filter_sublist, List.length_filter_le .., ?_⟩
  intro x
  by_cases hx : x ∈ xs
  · simp [hx, run, ok x hx]
  · simp [hx]

-- Each retained occurrence is counted, including duplicates.
theorem filterList_count [BEq α] [LawfulBEq α] {p : α → Outcome Bool} {xs ys : List α}
    (h : (filterList p xs).run = some ys) (x : α) :
    ys.count x = if (p x).run = some true then xs.count x else 0 := by
  obtain ⟨ok, rfl⟩ := (filterList_iff ..).mp h
  clear h
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.forall_mem_cons] at ok
    specialize ih ok.2
    by_cases e : a = x
    · subst a
      cases ha : (p x).value <;> simp [ha, run, ok.1] at ih ⊢ <;> omega
    · cases ha : (p a).value <;> simp [ha, e, ih]

end Outcome

namespace Term
variable {α β : Type}

def mapList (step : α → Term β) (xs : List α) : Term (List β) :=
  ⟨xs.mapM (fun x => (step x).eval), Outcome.mapList (fun x => (step x).out) xs, by
     simp only [Outcome.run_mapList, preserves]⟩

def filterList (step : α → Term Bool) (xs : List α) : Term (List α) :=
  ⟨xs.filterMapM (fun x => (step x).eval.map (fun b => if b then some x else none)),
   Outcome.filterList (fun x => (step x).out) xs, by
     simp only [Outcome.run_filterList, preserves]⟩

@[simp] theorem mapList_out (step : α → Term β) (xs : List α) :
    (mapList step xs).out = Outcome.mapList (fun x => (step x).out) xs := rfl

@[simp] theorem filterList_out (step : α → Term Bool) (xs : List α) :
    (filterList step xs).out = Outcome.filterList (fun x => (step x).out) xs := rfl

end Term
