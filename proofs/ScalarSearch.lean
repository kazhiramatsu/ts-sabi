import EarlyReturn
import ScalarCollections

/- The test sees the element and captured parameters. For a counted
   loop only the selected return expression additionally has the
   position as a number. The fallback has the original scope. -/
namespace Source.Scalar
variable {ρ α : Type}

abbrev SearchFrame (ρ : Type) (e : Element) := ρ × e.carrier
abbrev SearchHit (ρ : Type) (e : Element) := SearchFrame ρ e × JSNumber

def searchFrame (env : Env ρ) (e : Element) (indexed : Bool)
    (item array : List Nat) : Env (SearchFrame ρ e) :=
  let value : Typed (SearchFrame ρ e) := e.wrap fun p => Term.ret p.2
  if indexed then
    { env.reindex Prod.fst with
      current xs i := if xs = array ∧ i = item then some value else none }
  else push env item value

def searchHit (env : Env ρ) (indexed : Bool) (item : List Nat) : Env (ρ × JSNumber) :=
  let scope := env.reindex (fun (p : ρ × JSNumber) => p.1)
  if indexed then
    { scope with
      vars name := if name = item then some (.num fun p => Term.ret p.2) else scope.vars name }
  else scope

theorem searchHit_item (env : Env ρ) (e : Element) (item array : List Nat) :
    let scope := searchHit (searchFrame env e true item array) true item
    scope.vars item = some (.num fun p => Term.ret p.2) ∧
      scope.current array item = some ((e.wrap (fun (p : SearchFrame ρ e) =>
        Term.ret p.2)).reindex Prod.fst) := by
  simp [searchHit, searchFrame, Env.reindex]

def selectReturn (e : Element) (xs : Segment ρ e) (test : Typed (SearchFrame ρ e))
    (hit : SearchHit ρ e → Term α) (miss : ρ → Term α) (s : ρ) : Term α :=
  Term.bind (xs s) (Term.firstReturn (fun x => test.condition (s, x))
    (fun i x => hit ((s, x), i)) (miss s))

def searchResult (e : Element) (xs : Segment ρ e) (test : Typed (SearchFrame ρ e)) :
    Typed (SearchHit ρ e) → Typed ρ → Option (Typed ρ)
  | .big x, .big y => some (.big (selectReturn e xs test x y))
  | .bool x, .bool y => some (.bool (selectReturn e xs test x y))
  | .num x, .num y => some (.num (selectReturn e xs test x y))
  | .str x, .str y => some (.str (selectReturn e xs test x y))
  | .union d x, .union f y =>
    if d = f then some (.union d (selectReturn e xs test x y)) else none
  | .record s x, .record t y =>
    if h : t = s then
      let fallback : ρ → Term s.Payload := h ▸ y
      some (.record s (selectReturn e xs test x fallback))
    else none
  | .array a x, .array b y =>
    if h : b = a then
      let fallback : ρ → Term (List a.carrier) := h ▸ y
      some (.array a (selectReturn e xs test x fallback))
    else none
  | _, _ => none

end Source.Scalar
