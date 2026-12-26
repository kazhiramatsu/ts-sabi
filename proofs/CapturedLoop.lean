import InlineReduction
import ScalarCallbacks

/- A counted update reads xs[i] at the current position. All other
   argument reads are lifted from the same environment at every step.
   The counter is not available as an element in this scope. -/
namespace Source.Scalar
variable {ρ : Type}

def indexedFrame (env : Env ρ) (s e : Element) (acc array index : List Nat) :
    Env (Frame ρ s e) :=
  let inner := env.reducer s e acc index
  { inner with
    vars key := if key = index then none else inner.vars key
    current xs i := if xs = array ∧ i = index then some (itemVar s e) else none }

theorem current_iff (env : Env ρ) (s e : Element) (acc array index xs i : List Nat) :
    ((indexedFrame env s e acc array index).current xs i).isSome = true ↔
      xs = array ∧ i = index := by
  simp [indexedFrame]

theorem current_item (env : Env ρ) (s e : Element) (acc array index : List Nat) :
    (indexedFrame env s e acc array index).current array index = some (itemVar s e) ∧
      (indexedFrame env s e acc array index) index = none := by
  simp [indexedFrame]

theorem indexed_capture (env : Env ρ) (s e : Element) {acc index key : List Nat}
    (array : List Nat) (left : key ≠ acc) (right : key ≠ index) :
    (indexedFrame env s e acc array index) key =
      (env key).map (Typed.reindex Prod.fst) := by
  simp [indexedFrame, Env.reducer, left, right]

-- A counted update may also read i as a number or as the checked index
-- of a different sequence. The current input element remains in scope.
def Env.withCounter (env : Env ρ) (index : List Nat) : Env (ρ × Nat) :=
  { env.callbackIndex index with
    current := (env.reindex Prod.fst).current }

theorem Env.counter_lookup (env : Env ρ) (index array : List Nat) :
    (env.withCounter index).position index = some Prod.snd ∧
      (env.withCounter index) index =
        some (.num fun p => Term.ret (JSNumber.fromBig (Int.ofNat p.2))) ∧
      (env.withCounter index).current array index =
        (env.current array index).map (Typed.reindex Prod.fst) := by
  simp [withCounter, callbackIndex, Env.withIndex, reindex]

end Source.Scalar

namespace Term
variable {α β γ : Type}

@[simp] theorem fold_out (step : α → β → Term α) (s : α) (xs : List β) :
    (fold step s xs).out = Outcome.fold (fun a x => (step a x).out) s xs := rfl

-- A caller can check a length or another precondition and return before
-- evaluating the loop initializer. Even a fault in the initializer is then
-- unobservable. A fault in the test itself always takes precedence.
def beforeLoop (test : Term Bool) (hit : Term γ) (run : Option (Except Fault γ)) :
    Option (Except Fault γ) :=
  match test.execute with
  | .error f => some (.error f)
  | .ok true => some hit.execute
  | .ok false => run

theorem beforeLoop_eq (test : Term Bool) (hit : Term γ)
    {run : Option (Except Fault γ)} {tail : Term γ} (proof : run = some tail.execute) :
    beforeLoop test hit run = some (branch test hit tail).execute := by
  rw [beforeLoop, execute_branch, proof]
  cases test.execute with
  | error => rfl
  | ok b => cases b <;> rfl

theorem skipsLoop (test : Term Bool) (hit : Term γ)
    (run : Option (Except Fault γ)) (taken : test.execute = .ok true) :
    beforeLoop test hit run = some hit.execute := by
  rw [beforeLoop, taken]

def walkFold (xs : List β) (step : α → β → Term α) (seed : Term α) : Except Fault α :=
  seed.execute.bind fun a => xs.foldlM (fun s x => (step s x).execute) a

theorem walkFold_eq (xs : List β) (step : α → β → Term α) (seed : Term α) :
    walkFold xs step seed = (bind seed (fun s => fold step s xs)).execute := by
  simp only [walkFold, execute_bind, execute_fold]

theorem walkFold_finish (xs : List β) (step : α → β → Term α) (seed : Term α)
    (post : α → Term γ) :
    ((walkFold xs step seed).bind fun a => (post a).execute) =
      (bind (bind seed (fun s => fold step s xs)) post).execute := by
  simp only [walkFold_eq, execute_bind]

-- The environment closed over by step stays fixed across the boundary.
-- In particular, an original array argument still denotes the full array.
theorem walkFold_append (xs ys : List β) (step : α → β → Term α) (seed : Term α) :
    walkFold (xs ++ ys) step seed =
      (walkFold xs step seed).bind fun a => walkFold ys step (ret a) := by
  simp only [walkFold_eq, execute_bind, execute_fold_append]
  cases seed.execute <;> rfl

theorem walkFold_error (xs : List β) (step : α → β → Term α) (seed : Term α) (f : Fault) :
    walkFold xs step seed = .error f ↔
      seed.execute = .error f ∨
      ∃ s before x after a, seed.execute = .ok s ∧ xs = before ++ x :: after ∧
        (fold step s before).eval = some a ∧ (step a x).execute = .error f := by
  rw [walkFold_eq, execute_bind]
  cases h : seed.execute with
  | error g => simp [Except.bind]
  | ok s => simp [Except.bind, fold_error]

end Term
