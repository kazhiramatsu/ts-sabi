import ScalarCollections
import Iteration

/- A for-of statement evaluates the initializer first. An initialized
   reduce evaluates the receiver first. The accumulator and the current element
   are fresh bindings on each step. Both can be used together with the
   captured arguments of their enclosing function. -/
namespace Source.Scalar
variable {ρ α β : Type}

abbrev Frame (ρ : Type) (s e : Element) := ρ × s.carrier × e.carrier

def stateVar (s e : Element) : Typed (Frame ρ s e) :=
  s.wrap (fun p => Term.ret p.2.1)

def itemVar (s e : Element) : Typed (Frame ρ s e) :=
  e.wrap (fun p => Term.ret p.2.2)

def iterate (method : Bool) (seed : Term α) (values : Term (List β))
    (step : α → β → Term α) : Term α :=
  if method then Term.bind values fun xs => Term.bind seed fun a => Term.reduce step a xs
  else Term.bind seed fun a => Term.bind values fun xs => Term.fold step a xs

theorem iterate_order (seed : Term α) (values : Term (List β)) (step : α → β → Term α)
    (a b : Fault) (left : seed.execute = .error a) (right : values.execute = .error b) :
    (iterate false seed values step).execute = .error a ∧
      (iterate true seed values step).execute = .error b := by
  simp [iterate, Term.execute_bind, left, right, Except.bind]

theorem iterate_success (method : Bool) (seed : Term α) (values : Term (List β))
    (step : α → β → Term α) (a : α) (xs : List β)
    (init : seed.execute = .ok a) (input : values.execute = .ok xs) :
    (iterate method seed values step).execute =
      xs.foldlM (fun current x => (step current x).execute) a := by
  cases method <;> simp only [iterate, Bool.false_eq_true, ↓reduceIte, Term.execute_bind,
    input, init, Except.bind, Term.execute_reduce, Term.execute_fold]

theorem return_state (result : Term α) :
    (Term.bind result Term.ret).execute = result.execute := by
  rw [Term.execute_bind]
  cases result.execute <;> rfl

def runLoop (method : Bool) (s e : Element) (seed : Typed ρ) (xs : Segment ρ e)
    (step : Typed (Frame ρ s e)) : Option (Typed ρ) := do
  let start ← s.extract (← seed.returned s.kind)
  let next ← s.extract (← step.returned s.kind)
  some (s.wrap fun p => iterate method (start p) (xs p) (fun a x => next (p, a, x)))

def reduction (ds : List Coverage.Decl) (resolver : Resolver) (env : Env ρ) (e : Element)
    (xs : Segment ρ e) (name : List Nat) (seed : Typed ρ) : Option (Typed ρ) := do
  let [state, elem] := resolver.parameters name | none
  guard (elem = e.kind)
  let s ← state.element
  let step ← dispatch ds resolver (env.reindex Prod.fst) name [stateVar s e, itemVar s e]
  runLoop true s e seed xs step

end Source.Scalar
