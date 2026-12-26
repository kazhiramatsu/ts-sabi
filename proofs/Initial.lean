import Fold

/- When the initial state is an expression, evaluate it exactly once
   before entering the loop, even when the input is empty. -/
namespace Outcome
variable {α β : Type}

def start (seed : Outcome α) (step : α → β → Outcome α) (xs : List β) :=
  bind seed fun s => fold step s xs

def Initialized (P : α → Prop) (Q : β → Prop) (seed : Outcome α)
    (step : α → β → Outcome α) (post : List β → α → Outcome Bool) : Prop :=
  seed.ok = true ∧ FromState P Q step seed.value post

theorem start_empty (seed : Outcome α) (step : α → β → Outcome α) :
    (start seed step []).run = seed.run := by
  rw [start, run_bind]
  cases seed.run <;> rfl

theorem start_append (seed : Outcome α) (step : α → β → Outcome α) (xs ys : List β) :
    (start seed step (xs ++ ys)).run =
      (start seed step xs).run.bind (fun s => (fold step s ys).run) := by
  simp only [start, run_bind, fold_append, Option.bind_assoc]

theorem start_meets {P : α → Prop} {Q : β → Prop} {seed : Outcome α}
    {step : α → β → Outcome α} {post : List β → α → Outcome Bool}
    (valid : Initialized P Q seed step post) (xs : List β) (hx : ∀ e ∈ xs, Q e) :
    Meets (start seed step xs) (post xs) := by
  obtain ⟨r, hr, hp⟩ := (valid.2 xs hx).1
  refine ⟨r, ?_, hp⟩
  rw [start, run_bind, show seed.run = some seed.value from ite_eq_left valid.1]
  exact hr

theorem start_invariant (P : α → Prop) (Q : β → Prop) (seed : Outcome α)
    (step : α → β → Outcome α) (post : List β → α → Outcome Bool)
    (base : seed.ok = true ∧ P seed.value ∧ (post [] seed.value).run = some true)
    (preserve : ∀ xs acc item, (∀ e ∈ xs, Q e) → P acc → Q item →
      (post xs acc).run = some true →
      Meets (step acc item) (post (xs ++ [item])) ∧ P (step acc item).value) :
    Initialized P Q seed step post :=
  ⟨base.1, from_invariant P Q step seed.value post base.2.1 base.2.2 preserve⟩

theorem start_contract (P : α → Prop) (Q : β → Prop) (seed initial : Outcome α)
    (step spec : α → β → Outcome α) (same : α → α → Bool)
    (base : Agree seed initial ∧ P seed.value)
    (refl : ∀ s, P s → same s s = true)
    (h : ∀ s e, P s → Q e → Agree (step s e) (spec s e) ∧ P (step s e).value) :
    Initialized P Q seed step (fun xs result =>
      bind (start initial spec xs) (fun expected => ret (same expected result))) := by
  obtain ⟨⟨hs, hi, hv⟩, hp⟩ := base
  refine ⟨hs, ?_⟩
  intro xs hx
  have result := fold_contract P Q step spec same refl h seed.value xs hp hx
  simpa only [start, bind, hi, ← hv, Bool.true_and, ↓reduceIte] using result

end Outcome
