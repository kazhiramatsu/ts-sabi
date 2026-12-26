import ScalarTerms

namespace Source.Scalar
open Primitive
variable {ρ α : Type}

abbrev Arms (ρ : Type) := List (List UInt16 × Typed ρ)

private def select [Inhabited α] (read : Typed ρ → Option (ρ → Term α))
    (key : ρ → Term (List UInt16)) (arms : Arms ρ) (last : Option (Typed ρ)) :
    Option (ρ → Term α) := do
  let branches ← arms.mapM fun (tag, body) => do some (tag, ← read body)
  let fallback : ρ → Term α ← match last with
    | none => some fun (_ : ρ) => (Term.fail .noReturn : Term α)
    | some value => read value
  some fun s => Term.dispatch (key s) (branches.map fun (tag, t) => (tag, t s)) (fallback s)

def switchOn (k : Kind) (key : Typed ρ) (arms : Arms ρ) (last : Option (Typed ρ)) :
    Option (Typed ρ) := do
  let .str t := key | none
  if let .union d := k then
    let read := fun v => match v with
      | Typed.union given x => if given = d then some x else none
      | _ => none
    return .union d (← select read t arms last)
  if let .array e := k then
    let read : Typed ρ → Option (ρ → Term (List e.carrier)) := fun v => match v with
      | .array f x => if h : f = e then some (h ▸ x) else none
      | _ => none
    return .array e (← select read t arms last)
  let e ← k.element
  some (e.wrap (← select e.extract t arms last))

theorem label_return (d : Labels) (t : ρ → Term (List UInt16))
    (s : ρ) (v : List UInt16) :
    (Term.restrictText d.values (t s)).eval = some v ↔ (t s).eval = some v ∧ v ∈ d.values := by
  rw [← Term.preserves, ← Term.preserves (t s)]
  exact Outcome.restrictText_spec _ _ _

end Source.Scalar
