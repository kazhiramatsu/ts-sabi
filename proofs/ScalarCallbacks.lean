import ScalarCollections
import IndexedTransform

/- In a two-argument array callback the index is both a number value
   and an exact position usable by checked subscripting. -/
namespace Source.Scalar
variable {ρ : Type}

def Env.callbackIndex (env : Env ρ) (name : List Nat) : Env (ρ × Nat) :=
  { env.withIndex name with
    vars := fun key => if key = name then
      some (.num fun p => Term.ret (JSNumber.fromBig (Int.ofNat p.2)))
    else (env key).map (Typed.reindex Prod.fst) }

theorem Env.callback_binding (env : Env ρ) (name : List Nat) :
    (env.callbackIndex name).position name = some Prod.snd ∧
      (env.callbackIndex name) name =
        some (.num fun p => Term.ret (JSNumber.fromBig (Int.ofNat p.2))) := by
  simp [callbackIndex, withIndex]

theorem Env.callback_capture (env : Env ρ) {name key : List Nat} (other : key ≠ name) :
    (env.callbackIndex name) key = (env key).map (Typed.reindex Prod.fst) ∧
      (env.callbackIndex name).position key = (env.position key).map (· ∘ Prod.fst) := by
  simp [callbackIndex, withIndex, other]

def indexedCallback (e : Element) (t : Segment ρ e) (field : List Nat)
    (body : Typed ((ρ × e.carrier) × Nat)) : Option (Typed ρ) := do
  if field == letters "map" then
    let dest ← body.kind.element
    let f ← dest.extract body
    return .array dest fun s => Term.bind (t s) (Term.mapIndexed fun x i => f ((s, x), i))
  let p := fun s x i => body.condition ((s, x), i)
  if field == letters "filter" then
    return .array e fun s => Term.bind (t s) (Term.filterIndexed (p s))
  if field == letters "find" then
    return ← e.optional fun s => Term.bind (t s) (Term.findIndexed (p s))
  if field == letters "findIndex" then
    return .num fun s => Term.bind (t s) (Term.findIndexWithIndex (p s))
  if field == letters "every" then
    return indexed e t body
  if field == letters "some" then
    return .bool fun s => Term.bind (t s) (Term.someIndexed (p s))
  none

end Source.Scalar
