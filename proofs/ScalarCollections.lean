import ScalarSequence
import ScalarFlow
import Transform
import Indexed

/- The same list of segments can describe a literal or a native concat.
   These differ at the upper bound, even with exactly the same elements.
   A segment always has the element type determined by the first piece
   or by the declared target. -/
namespace Source.Scalar
variable {ρ α : Type}

abbrev Segment (ρ : Type) (e : Element) := ρ → Term (List e.carrier)

inductive Piece (ρ : Type) where
  | item (value : Typed ρ)
  | spread (value : Typed ρ)

def Piece.element : Piece ρ → Option Element
  | .item x => x.kind.element
  | .spread (.array e _) => some e
  | _ => none

def Piece.segment (e : Element) : Piece ρ → Option (Segment ρ e)
  | .spread (.array f t) => if h : f = e then some (h ▸ t) else none
  | .item x => do
    let t ← e.extract (← x.returned e.kind)
    some fun s => Term.unary (t s) (fun v => [v])
  | _ => none

def concatenate (first : ρ → Term (List α)) (rest : List (ρ → Term (List α))) :=
  rest.foldl (fun acc t s => Term.append (acc s) (t s)) first

theorem concatenate_start (first : ρ → Term (List α)) (rest : List (ρ → Term (List α)))
    (s : ρ) (fault : Fault) (failed : (first s).execute = .error fault) :
    (concatenate first rest s).execute = .error fault := by
  induction rest generalizing first with
  | nil => exact failed
  | cons t rest ih =>
    apply ih (fun x => Term.append (first x) (t x))
    rw [Term.append, Term.execute_binary, failed]
    rfl

def literal (expected : Option Element) (parts : List (Piece ρ)) : Option (Typed ρ) := do
  let e ← expected <|> parts.head?.bind Piece.element
  let segments ← parts.mapM (Piece.segment e)
  let joined : Segment ρ e := match segments with
    | [] => fun _ => Term.ret []
    | x :: xs => concatenate x xs
  some (.array e fun s => Term.arrayLiteral (joined s))

def concat (e : Element) (t : Segment ρ e) (args : List (Typed ρ)) : Option (Typed ρ) := do
  let segments ← args.mapM fun x =>
    match x with
    | .array .. => Piece.segment e (.spread x)
    | _ => Piece.segment e (.item x)
  some (.array e fun s => Term.makeArray (concatenate t segments s))

def accessPosition (i : ρ → Nat) : Typed ρ → Option (Typed ρ)
  | .str t => some (.str fun s => Term.unary (Term.atIndex (t s) (i s)) JSText.unit)
  | .array e t => some (e.wrap fun s => Term.atIndex (t s) (i s))
  | _ => none

def callbackMethod (field : List Nat) : Bool :=
  ["map", "filter", "find", "findIndex", "some", "every"].any (fun s => field == letters s)

def callback (e : Element) (t : Segment ρ e) (field : List Nat)
    (body : Typed (ρ × e.carrier)) : Option (Typed ρ) := do
  if field == letters "map" then
    let dest ← body.kind.element
    let f ← dest.extract body
    return .array dest fun s => Term.bind (t s) (Term.mapList fun x => f (s, x))
  let p := fun s x => body.condition (s, x)
  if field == letters "filter" then
    return .array e fun s => Term.bind (t s) (Term.filterList (p s))
  if field == letters "find" then
    return ← e.optional fun s => Term.bind (t s) (Term.findItem (p s))
  if field == letters "findIndex" then
    return .num fun s => Term.bind (t s) (Term.findIndex (p s))
  if field == letters "every" then
    return .bool fun s => Term.bind (t s) (Term.every (p s))
  if field == letters "some" then
    return .bool fun s => Term.bind (t s) (Term.someIn (p s))
  none

def indexed (e : Element) (t : Segment ρ e)
    (body : Typed ((ρ × e.carrier) × Nat)) : Typed ρ :=
  .bool fun s => Term.bind (t s) (Term.everyIndexed fun x i => body.condition ((s, x), i))

end Source.Scalar
