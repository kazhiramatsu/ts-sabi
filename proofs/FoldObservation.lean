import FoldTransform
import IndexedReduction

/- Success of a reducer need only be established at positions that
   actually occur in its input. The separate value equations below
   apply after both the implementation and the specification succeed. -/
namespace Outcome
variable {α β : Type}

@[simp] theorem fold_empty (step : α → β → Outcome α) (s : α) : fold step s [] = ret s := rfl

theorem fold_on {step : α → β → Outcome α} {s : α} {xs : List β}
    (safe : ∀ a x, x ∈ xs → (step a x).ok = true) : (fold step s xs).ok = true := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [fold, bind_success _ _ (safe s x (List.mem_cons_self ..))]
    exact ih (fun a y h => safe a y (List.mem_cons_of_mem _ h))

-- Two implementations may represent the same running result by different
-- states. This law is used on payloads after proving success separately.
theorem fold_rel {γ : Type} {f : α → β → Outcome α} {g : γ → β → Outcome γ}
    {s : α} {t : γ} {xs : List β} (rel : α → γ → Prop) (base : rel s t)
    (step : ∀ a b x, x ∈ xs → rel a b → rel (f a x).value (g b x).value) :
    rel (fold f s xs).value (fold g t xs).value := by
  induction xs generalizing s t with
  | nil => exact base
  | cons x xs ih =>
    exact ih (step s t x (List.mem_cons_self ..) base)
      (fun a b y h => step a b y (List.mem_cons_of_mem _ h))

theorem fold_project {γ : Type} {f : α → β → Outcome α} {g : γ → β → Outcome γ}
    {s : α} {t : γ} {xs : List β} {view : α → γ} (base : view s = t)
    (step : ∀ a x, view (f a x).value = (g (view a) x).value) :
    view (fold f s xs).value = (fold g t xs).value :=
  fold_rel (fun a b => view a = b) base (fun a _ x _ h => h ▸ step a x)

theorem fold_positions {step : α → β × Nat → Outcome α} {s : α} {xs : List β}
    (safe : ∀ a i (hi : i < xs.length), (step a (xs[i], i)).ok = true) :
    (fold step s xs.zipIdx).ok = true :=
  fold_on (fun a => (forall_zip xs (fun x i => (step a (x, i)).ok = true)).mpr (safe a))

theorem fold_positions_value {f g : α → β × Nat → Outcome α} {s : α} {xs : List β}
    (same : ∀ a i (hi : i < xs.length),
      (f a (xs[i], i)).value = (g a (xs[i], i)).value) :
    (fold f s xs.zipIdx).value = (fold g s xs.zipIdx).value := by
  suffices agree : ∀ ys : List (β × Nat), (∀ e ∈ ys, e ∈ xs.zipIdx) →
      ∀ a, (fold f a ys).value = (fold g a ys).value from
    agree xs.zipIdx (fun _ h => h) s
  intro ys
  induction ys with
  | nil => intros; rfl
  | cons e ys ih =>
    intro subset a
    have h : (f a e).value = (g a e).value :=
      (forall_zip xs (fun x i => (f a (x, i)).value = (g a (x, i)).value)).mpr
        (same a) e (subset e (List.mem_cons_self ..))
    simp only [fold, bind, h]
    exact ih (fun y hy => subset y (List.mem_cons_of_mem _ hy)) _

theorem count_values {step : Int → β → Outcome Int} {p : β → Bool} {xs : List β}
    (same : ∀ a x, (step a x).value = if p x then a + 1 else a) :
    (fold step 0 xs).value = ((xs.filter p).length : Int) := by
  suffices h : ∀ a, (fold step a xs).value = a + ((xs.filter p).length : Int) by
    simpa using h 0
  induction xs with
  | nil => intro a; simp [fold]
  | cons x xs ih =>
    intro a
    simp only [fold, bind, ih, same, List.filter_cons]
    cases p x <;> simp <;> omega

theorem all_values {step : Bool → β → Outcome Bool} {p : β → Bool} {xs : List β}
    (same : ∀ a x, (step a x).value = (a && p x)) :
    (fold step true xs).value = xs.all p := by
  suffices h : ∀ a, (fold step a xs).value = (a && xs.all p) from h true
  induction xs with
  | nil => intro a; simp [fold]
  | cons x xs ih => intro a; simp [fold, ih, same, Bool.and_assoc]

theorem any_values {step : Bool → β → Outcome Bool} {p : β → Bool} {xs : List β}
    (same : ∀ a x, (step a x).value = (a || p x)) :
    (fold step false xs).value = xs.any p := by
  suffices h : ∀ a, (fold step a xs).value = (a || xs.any p) from h false
  induction xs with
  | nil => intro a; simp [fold]
  | cons x xs ih => intro a; simp [fold, ih, same, Bool.or_assoc]

-- For a Boolean state, knowing the absorbing case suffices to recover
-- the predicate applied to each element. These equalities can also be
-- used under the final return expression of a loop.
theorem accumulates_all (step : Bool → β → Outcome Bool) (xs : List β)
    (done : ∀ x, (step false x).value = false) :
    (fold step true xs).value = xs.all (fun x => (step true x).value) := by
  apply all_values
  intro a x
  cases a <;> simp [done]

theorem accumulates_any (step : Bool → β → Outcome Bool) (xs : List β)
    (done : ∀ x, (step true x).value = true) :
    (fold step false xs).value = xs.any (fun x => (step false x).value) := by
  apply any_values
  intro a x
  cases a <;> simp [done]

theorem mismatch_values {step : Bool → β → Outcome Bool} {p : β → Bool} {xs : List β}
    (same : ∀ a x, (step a x).value = (a || !p x)) :
    (fold step false xs).value = !xs.all p := by
  rw [List.all_eq_not_any_not, Bool.not_not]
  exact any_values same

theorem never_values {step : Bool → β → Outcome Bool} {p : β → Bool} {xs : List β}
    (same : ∀ a x, (step a x).value = (a && !p x)) :
    (fold step true xs).value = !xs.any p := by
  rw [List.any_eq_not_all_not, Bool.not_not]
  exact all_values same

end Outcome
