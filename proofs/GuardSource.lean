import Surface
import Quoted
import Value

/- Parse the type predicate fragment from source independently of the Rust
   AST. The type and expression parsers respect the precedence of &, |, !,
   && and ||. Failure to consume a clause leaves no certificate. -/
namespace Source
open Primitive

private def atomType (name : List Nat) : Option Ty :=
  if name == letters "string" then some (.atom .str)
  else if name == letters "number" then some (.atom .num)
  else if name == letters "bigint" then some (.atom .big)
  else if name == letters "boolean" then some (.atom .bool)
  else if name == letters "symbol" then some (.atom .sym)
  else if name == letters "null" then some (.atom .null)
  else if name == letters "undefined" then some (.atom .undef)
  else if name == letters "never" then some .never
  else none

def chain {α : Type} (sep : Item → Bool) (part : List Item → Option α)
    (combine : α → α → α) (ts : List Item) : Option α := do
  let first :: rest := ts.splitOnP sep | none
  let start ← part first
  rest.foldlM (fun a next => (part next).map (combine a)) start

private def dropLeading (code : Nat) (ts : List Item) : List Item :=
  if ts.head?.any (Item.atCode code) then ts.tail else ts

def readType : Nat → List Item → Option Ty
  | 0, _ => none
  | fuel + 1, ts =>
    let atom : List Item → Option Ty := fun xs =>
      match xs with
      | [.word name] => atomType name
      | [.group 40 inner] => readType fuel inner
      | _ => none
    let inter := fun xs => chain (Item.atCode 38) atom Ty.inter (dropLeading 38 xs)
    chain (Item.atCode 124) inter Ty.union (dropLeading 124 ts)

def nameTag (name : List Nat) : Option Guard :=
  if name == letters "string" then some .str
  else if name == letters "number" then some .num
  else if name == letters "bigint" then some .big
  else if name == letters "boolean" then some .bool
  else if name == letters "symbol" then some .sym
  else if name == letters "object" then some .obj
  else if name == letters "undefined" then some .undef
  else if name == letters "function" then some .fn
  else none

def stripParens : Nat → List Item → List Item
  | fuel + 1, [.group 40 inner] => stripParens fuel inner
  | _, ts => ts

private def isParam (param : List Nat) : List Item → Bool
  | [.word name] => name == param
  | _ => false

private def compareGuard (fuel : Nat) (param : List Nat) (globalUndefined strict : Bool)
    (left right : List Item) : Option Expr := do
  match left, right with
  | .word op :: rest, [.quoted raw] =>
    guard (strict && op == letters "typeof" && isParam param (stripParens fuel rest))
    some (.test (← nameTag (← unescape .plain [] raw)))
  | _, [.word name] =>
    guard (isParam param left)
    let test ← if name == letters "null" then some NullTest.null
      else if globalUndefined && name == letters "undefined" then some .undef
      else none
    some (.missing (if strict then test else .either))
  | _, _ => none

private def equality : Item → Bool
  | .equal .. => true
  | _ => false

private def comparison (fuel : Nat) (param : List Nat) (globalUndefined : Bool)
    (ts : List Item) : Option Expr := do
  let (xs, rest) := ts.span fun t => !equality t
  let .equal strict positive :: ys := rest | none
  let l := stripParens fuel xs
  let r := stripParens fuel ys
  let test := compareGuard fuel param globalUndefined strict
  let g ← test l r <|> test r l
  some (if positive then g else .neg g)

def readExpr (param : List Nat) (globalUndefined : Bool) : Nat → List Item → Option Expr
  | 0, _ => none
  | fuel + 1, ts =>
    let atom : List Item → Option Expr := fun xs =>
      match xs with
      | [.word w] =>
        if w == letters "true" then some (.lit true)
        else if w == letters "false" then some (.lit false)
        else none
      | [.group 40 inner] => readExpr param globalUndefined fuel inner
      | .punct 33 :: tail => do
        -- ! binds more tightly than equality. In !x === null the
        -- comparison is against a Boolean, outside this guard fragment.
        guard (!tail.any equality)
        (readExpr param globalUndefined fuel tail).map Expr.neg
      | _ => comparison fuel param globalUndefined xs
    let both := chain (fun t => match t with | .andOp => true | _ => false) atom Expr.both
    chain (fun t => match t with | .orOp => true | _ => false) both Expr.either ts

private def withoutSemicolon (ts : List Item) : List Item :=
  if ts.getLast?.any (Item.atCode 59) then ts.dropLast else ts

private def expressionBody (b : Coverage.Binding) : List Item → Option (List Item)
  | [.group 123 (.word ret :: body)] =>
    if ret == letters "return" then some (withoutSemicolon body) else none
  | ts =>
    if b = .arrow then some ts else none

def readPredicate (fuel : Nat) (globalUndefined : Bool) (e : Entry) : Option Predicate := do
  guard e.head.predicate
  let [param] := e.head.parameters | none
  let [args] := e.paramTypes | none
  let .word subject :: .word keyword :: target := e.result | none
  guard (subject == param && keyword == letters "is")
  let domain ← readType fuel args
  let target ← readType fuel target
  let items ← expressionBody e.head.binding e.body
  let expr ← readExpr param (globalUndefined && param != letters "undefined") fuel items
  some ⟨domain, target, expr⟩

def predicate (text : List Nat) (ds : List Coverage.Decl) (id : Nat) : Option Predicate := do
  let e ← lookup text ds id
  let globalUndefined := !(ds.any fun d => d.name == letters "undefined")
  readPredicate text.length globalUndefined e

def GuardCorrect (text : List Nat) (ds : List Coverage.Decl) (id : Nat) : Prop :=
  ∃ p, predicate text ds id = some p ∧ ValidGuard p

theorem guard_correct {text : List Nat} {ds : List Coverage.Decl} {id : Nat} {p : Predicate}
    (h : predicate text ds id = some p) :
    ValidGuard p ↔ GuardCorrect text ds id := by
  simp [GuardCorrect, h]

end Source
