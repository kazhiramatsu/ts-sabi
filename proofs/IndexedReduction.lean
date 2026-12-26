import InlineReduction
import ScalarCallbacks

/- The third reducer argument advances after each successful step, even
   when the accumulator is unchanged. A suffix starts at the position
   immediately after the prefix. -/
namespace Term
variable {α β : Type}

def reduceFrom (step : α → β → Nat → Term α) (start : Nat) (s : α) (xs : List β) :=
  fold (fun a e => step a e.1 e.2) s (xs.zipIdx start)

def reduceIndexed (step : α → β → Nat → Term α) (s : α) (xs : List β) :=
  reduceFrom step 0 s xs

@[simp] theorem reduceIndexed_out (step : α → β → Nat → Term α) (s : α) (xs : List β) :
    (reduceIndexed step s xs).out =
      Outcome.fold (fun a e => (step a e.1 e.2).out) s xs.zipIdx := rfl

theorem reduceFrom_cons (step : α → β → Nat → Term α) (i : Nat) (s : α)
    (x : β) (xs : List β) :
    (reduceFrom step i s (x :: xs)).execute =
      (step s x i).execute.bind (fun a => (reduceFrom step (i + 1) a xs).execute) := by
  rw [reduceFrom, List.zipIdx_cons, execute_fold_cons]
  rfl

theorem reduceFrom_append (step : α → β → Nat → Term α) (i : Nat) (s : α)
    (xs ys : List β) :
    (reduceFrom step i s (xs ++ ys)).execute =
      (reduceFrom step i s xs).execute.bind fun a =>
        (reduceFrom step (i + xs.length) a ys).execute := by
  rw [reduceFrom, List.zipIdx_append, execute_fold_append]
  rfl

theorem reduceIndexed_chunks (step : α → β → Nat → Term α) (s : α) (xs ys : List β) :
    (reduceIndexed step s (xs ++ ys)).execute =
      (reduceIndexed step s xs).execute.bind fun a =>
        (reduceFrom step xs.length a ys).execute := by
  simpa only [reduceIndexed, Nat.zero_add] using reduceFrom_append step 0 s xs ys

theorem reduceFrom_ignore (step : α → β → Term α) (i : Nat) (s : α) (xs : List β) :
    (reduceFrom (fun a x _ => step a x) i s xs).execute = (reduce step s xs).execute := by
  rw [reduce_eq_fold]
  induction xs generalizing i s with
  | nil => rfl
  | cons x xs ih =>
    rw [reduceFrom_cons, execute_fold_cons]
    exact congrArg (Except.bind _) (funext fun a => ih _ a)

theorem reduceFrom_error (step : α → β → Nat → Term α) (i : Nat) (s : α)
    (xs : List β) (fault : Fault) :
    (reduceFrom step i s xs).execute = .error fault ↔
      ∃ before x after a, xs = before ++ x :: after ∧
        (reduceFrom step i s before).execute = .ok a ∧
        (step a x (i + before.length)).execute = .error fault := by
  constructor
  · induction xs generalizing i s with
    | nil => intro h; contradiction
    | cons x xs ih =>
      rw [reduceFrom_cons]
      cases h : (step s x i).execute with
      | error other =>
        intro e
        have eq : other = fault := Except.error.inj e
        exact ⟨[], x, xs, s, rfl, rfl, eq ▸ h⟩
      | ok a =>
        intro e
        obtain ⟨before, y, after, b, parts, ok, failed⟩ := ih (i + 1) a e
        refine ⟨x :: before, y, after, b, by simp [parts], ?_, ?_⟩
        · rw [reduceFrom_cons, h]
          exact ok
        · rw [List.length_cons, show i + (before.length + 1) = i + 1 + before.length by omega]
          exact failed
  · rintro ⟨before, x, after, a, rfl, ok, failed⟩
    rw [reduceFrom_append, ok]
    change (reduceFrom step (i + before.length) a (x :: after)).execute = _
    rw [reduceFrom_cons, failed]
    rfl

end Term

namespace Source.Scalar

def indexedReduction {ρ : Type} (method : Bool) (s e : Element) (seed : Typed ρ) (xs : Segment ρ e)
    (step : Typed (Frame ρ s e × Nat)) : Option (Typed ρ) := do
  let start ← s.extract (← seed.returned s.kind)
  let next ← s.extract (← step.returned s.kind)
  some (s.wrap fun p =>
    let loop := Term.reduceIndexed (fun b x i => next ((p, b, x), i))
    if method then Term.bind (xs p) fun vs => Term.bind (start p) fun a => loop a vs
    else Term.bind (start p) fun a => Term.bind (xs p) (loop a))

end Source.Scalar
