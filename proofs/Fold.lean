import Outcome

namespace Outcome
variable {α β : Type}

-- A dense, stable array is modeled by a list in iteration order.
def fold (step : α → β → Outcome α) (state : α) : List β → Outcome α
  | [] => ret state
  | x :: xs => bind (step state x) fun next => fold step next xs

theorem run_fold (step : α → β → Outcome α) (s : α) (xs : List β) :
    (fold step s xs).run = xs.foldlM (fun a b => (step a b).run) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [fold, run_bind, List.foldlM_cons]
    simp only [ih]
    rfl

theorem fold_append (step : α → β → Outcome α) (s : α) (xs ys : List β) :
    (fold step s (xs ++ ys)).run =
      (fold step s xs).run.bind (fun next => (fold step next ys).run) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, fold, run_bind, ih, Option.bind_assoc]

def Agree (x y : Outcome α) : Prop :=
  x.ok = true ∧ y.ok = true ∧ x.value = y.value

-- The predicates restrict states and elements to the declared domains,
-- including binary64 encodings and the UTF-16 length bound.
def VerifiedFold (P : α → Prop) (Q : β → Prop) (step : α → β → Outcome α)
    (post : α → List β → α → Outcome Bool) : Prop :=
  ∀ s xs, P s → (∀ e ∈ xs, Q e) →
    Meets (fold step s xs) (post s xs) ∧ P (fold step s xs).value

theorem fold_agree (P : α → Prop) (Q : β → Prop)
    (step spec : α → β → Outcome α)
    (h : ∀ s e, P s → Q e → Agree (step s e) (spec s e) ∧ P (step s e).value)
    (s : α) (xs : List β) (hs : P s) (hxs : ∀ e ∈ xs, Q e) :
    Agree (fold step s xs) (fold spec s xs) ∧ P (fold step s xs).value := by
  induction xs generalizing s with
  | nil => exact ⟨⟨rfl, rfl, rfl⟩, hs⟩
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hxs
    obtain ⟨⟨ha, hb, hv⟩, hp⟩ := h s x hs hxs.1
    simpa [fold, Agree, ha, hb, ← hv] using ih _ hp hxs.2

theorem fold_contract (P : α → Prop) (Q : β → Prop)
    (step spec : α → β → Outcome α) (same : α → α → Bool)
    (refl : ∀ s, P s → same s s = true)
    (h : ∀ s e, P s → Q e → Agree (step s e) (spec s e) ∧ P (step s e).value) :
    VerifiedFold P Q step (fun s xs result =>
      bind (fold spec s xs) (fun expected => ret (same expected result))) := by
  intro s xs hs hxs
  obtain ⟨⟨ha, hb, hv⟩, hp⟩ := fold_agree P Q step spec h s xs hs hxs
  exact ⟨by simp [meets_iff, check, ha, hb, ← hv, refl _ hp], hp⟩

private theorem returned_value {x : Outcome α} {v : α} (h : x.run = some v) :
    x.value = v := by
  unfold run at h
  split at h <;> simp_all

-- A non-loop postcondition can itself be an invariant over processed
-- prefixes. The inductive step checks the updated state domain as well.
def FromState (P : α → Prop) (Q : β → Prop) (step : α → β → Outcome α)
    (s : α) (post : List β → α → Outcome Bool) : Prop :=
  ∀ xs, (∀ e ∈ xs, Q e) → Meets (fold step s xs) (post xs) ∧ P (fold step s xs).value

theorem from_invariant (P : α → Prop) (Q : β → Prop) (step : α → β → Outcome α)
    (s : α) (post : List β → α → Outcome Bool) (hs : P s)
    (base : (post [] s).run = some true)
    (preserve : ∀ xs acc item, (∀ e ∈ xs, Q e) → P acc → Q item →
      (post xs acc).run = some true →
      Meets (step acc item) (post (xs ++ [item])) ∧ P (step acc item).value) :
    FromState P Q step s post := by
  intro xs
  suffices ∀ ys : List β, (∀ e ∈ ys.reverse, Q e) →
      Meets (fold step s ys.reverse) (post ys.reverse) ∧ P (fold step s ys.reverse).value by
    simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => exact fun _ => ⟨⟨s, rfl, base⟩, hs⟩
  | cons item ys ih =>
    rw [List.reverse_cons]
    intro valid
    have hx : ∀ e ∈ ys.reverse, Q e := fun e he => valid e (List.mem_append_left _ he)
    obtain ⟨⟨acc, hacc, hpost⟩, hp⟩ := ih hx
    rw [returned_value hacc] at hp
    obtain ⟨⟨next, hnext, hvalid⟩, hn⟩ :=
      preserve ys.reverse acc item hx hp (valid _ (by simp)) hpost
    have he : (fold step s (ys.reverse ++ [item])).run = some next := by
      simp only [fold_append, hacc, Option.bind_some, fold, run_bind, hnext, run_ret]
    exact ⟨⟨next, he, hvalid⟩, by rw [returned_value he, ← returned_value hnext]; exact hn⟩

theorem fold_invariant (P : α → Prop) (Q : β → Prop) (step : α → β → Outcome α)
    (post : α → List β → α → Outcome Bool)
    (base : ∀ s, P s → (post s [] s).run = some true)
    (preserve : ∀ s xs acc item, P s → (∀ e ∈ xs, Q e) → P acc → Q item →
      (post s xs acc).run = some true →
      Meets (step acc item) (post s (xs ++ [item])) ∧ P (step acc item).value) :
    VerifiedFold P Q step post := fun s xs hs =>
  from_invariant P Q step s (post s) hs (base s hs)
    (fun ys acc item => preserve s ys acc item hs) xs

-- Connect every checked prefix (including the empty and final prefixes)
-- to a continuation of the very same execution.
def RunsThrough (step : α → β → Outcome α)
    (post : α → List β → α → Outcome Bool)
    (s : α) (xs : List β) (i : Nat) : Prop :=
    ∃ acc result,
      (fold step s (xs.take i)).run = some acc ∧
      (post s (xs.take i) acc).run = some true ∧
      (fold step acc (xs.drop i)).run = some result ∧
      (fold step s xs).run = some result

theorem from_prefixes {P : α → Prop} {Q : β → Prop} {s : α}
    {step : α → β → Outcome α} {post : List β → α → Outcome Bool}
    (valid : FromState P Q step s post)
    (xs : List β) (i : Nat) (hx : ∀ e ∈ xs, Q e) :
    RunsThrough step (fun _ => post) s xs i := by
  obtain ⟨⟨acc, hacc, hpost⟩, _⟩ :=
    valid (xs.take i) (fun e he => hx e (List.mem_of_mem_take he))
  obtain ⟨⟨result, hresult, _⟩, _⟩ := valid xs hx
  refine ⟨acc, result, hacc, hpost, ?_, hresult⟩
  have combined := fold_append step s (xs.take i) (xs.drop i)
  rw [List.take_append_drop, hacc, hresult] at combined
  exact combined.symm

theorem fold_prefixes {P : α → Prop} {Q : β → Prop}
    {step : α → β → Outcome α} {post : α → List β → α → Outcome Bool}
    (valid : VerifiedFold P Q step post)
    (s : α) (xs : List β) (i : Nat) (hs : P s) (hx : ∀ e ∈ xs, Q e) :
    RunsThrough step post s xs i :=
  from_prefixes (P := P) (Q := Q) (post := post s) (fun ys => valid s ys hs) xs i hx

end Outcome
