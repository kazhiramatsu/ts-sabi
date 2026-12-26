import ScalarIteration

/- An inline reducer binds a fresh accumulator and element on each call
   and reads the same surrounding arguments throughout the reduction. -/
namespace Source.Scalar
variable {ρ : Type}

def Env.reducer (env : Env ρ) (s e : Element) (acc item : List Nat) :
    Env (Frame ρ s e) where
  vars key :=
    if key = acc then some (stateVar s e)
    else if key = item then some (itemVar s e)
    else (env key).map (Typed.reindex Prod.fst)
  position key := if key = acc ∨ key = item then none
    else (env.position key).map (· ∘ Prod.fst)
  current xs i := if acc = xs ∨ acc = i ∨ item = xs ∨ item = i then none
    else (env.current xs i).map (Typed.reindex Prod.fst)
  candidates key rows := if key = acc ∨ key = item then rows else env.candidates key rows

theorem Env.reducer_binding (env : Env ρ) (s e : Element) {acc item : List Nat}
    (distinct : item ≠ acc) :
    (env.reducer s e acc item) acc = some (stateVar s e) ∧
      (env.reducer s e acc item) item = some (itemVar s e) ∧
      (env.reducer s e acc item).position acc = none ∧
      (env.reducer s e acc item).position item = none := by
  simp [reducer, distinct]

theorem Env.reducer_capture (env : Env ρ) (s e : Element) {acc item key : List Nat}
    (left : key ≠ acc) (right : key ≠ item) :
    (env.reducer s e acc item) key = (env key).map (Typed.reindex Prod.fst) ∧
      (env.reducer s e acc item).position key = (env.position key).map (· ∘ Prod.fst) := by
  simp [reducer, left, right]

end Source.Scalar
