import Certificate

set_option backward.match.sparseCases false

/-!
A reader for the TypeScript side of the optional M1 integration.
Only one required, explicitly typed bigint parameter and an explicit bigint
result are permitted. The AST records binding identity and operator structure.
Positions on the JS side are metadata, checked independently by M1.
-/

namespace TypedErasure

inductive Expr where
  | arg
  | big (n : Nat)
  | quotient (lhs rhs : Expr)
  | shortAnd (lhs rhs : Expr)
  | call (name : String) (actual : Expr)
  deriving Repr

structure Decl where
  exported : Bool
  name : String
  param : String
  body : Expr
  deriving Repr

namespace Reader

private inductive Kind where
  | exported | fn | ret | bigint
  | name (s : String) | big (n : Nat)
  | left | right | start | stop | colon | semi | divide | conj

private structure Token where
  kind : Kind
  line : Bool

private abbrev Input := List Token

-- Maximal ASCII identifiers. Reading the entire word prevents such prefixes as
-- "bigintX" and "return1n" from being split at a convenient position.
private def takeWord (acc : List Char) : List Char → List Char × List Char
  | [] => (acc.reverse, [])
  | c :: cs =>
    if JsProof.idPart c then takeWord (c :: acc) cs else (acc.reverse, c :: cs)

private def decimal (n : Nat) : List Char → Option Nat
  | ['n'] => some n
  | c :: cs => if JsProof.digit c then decimal (n * 10 + (c.toNat - 48)) cs else none
  | [] => none

private def word (chars : List Char) : Option Kind := do
  let c :: tail := chars | none
  if JsProof.digit c then
    if c = '0' then
      guard (tail = ['n'])
      return .big 0
    return .big (← decimal (c.toNat - 48) tail)
  let s := String.ofList chars
  if s = "function" then return .fn
  if s = "export" then return .exported
  if s = "return" then return .ret
  if s = "bigint" then return .bigint
  guard (JsProof.identifier s)
  return .name s

private def token (c : Char) (cs : List Char) : Option (Kind × List Char) := do
  if JsProof.idPart c then
    let (xs, rest) := takeWord [c] cs
    return (← word xs, rest)
  match c, cs with
  | '&', '&' :: rest => some (.conj, rest)
  | '/', '/' :: _ | '/', '*' :: _ => none
  | '/', _ => some (.divide, cs)
  | '(', _ => some (.left, cs)
  | ')', _ => some (.right, cs)
  | '{', _ => some (.start, cs)
  | '}', _ => some (.stop, cs)
  | ':', _ => some (.colon, cs)
  | ';', _ => some (.semi, cs)
  | _, _ => none

private def tokenize (tokens : Input) (line : Bool) : Nat → List Char → Option Input
  | _, [] => some tokens.reverse
  | 0, _ => none
  | n+1, c :: cs => do
    if c = '\n' ∨ c = '\r' then
      tokenize tokens true n cs
    else if c = ' ' ∨ c = '\t' then
      tokenize tokens line n cs
    else
      let (k, rest) ← token c cs
      tokenize (⟨k, line⟩ :: tokens) false n rest

private abbrev Parse := Input → Option (Expr × Input)

/-- In each precedence class, fold the operand sequence from the left. -/
private def more (sep : Kind → Bool) (combine : Expr → Expr → Expr)
    (operand : Parse) : Nat → Expr → Input → Option (Expr × Input)
  | _, lhs, [] => some (lhs, [])
  | 0, _, _ => none
  | n+1, lhs, t :: ts => do
    if sep t.kind then
      let (rhs, tail) ← operand ts
      more sep combine operand n (combine lhs rhs) tail
    else
      return (lhs, t :: ts)

private def chain (sep : Kind → Bool) (combine : Expr → Expr → Expr)
    (operand : Parse) (input : Input) : Option (Expr × Input) := do
  let (e, ts) ← operand input
  more sep combine operand (ts.length + 1) e ts

private def atom (param : String) (nested : Parse) : Parse
  | ⟨.big n, _⟩ :: ts => some (.big n, ts)
  | ⟨.name name, _⟩ :: ⟨.left, _⟩ :: ts => do
    guard (name ≠ param)
    let (e, ⟨.right, _⟩ :: tail) ← nested ts | none
    return (.call name e, tail)
  | ⟨.name name, _⟩ :: ts => if name = param then some (.arg, ts) else none
  | ⟨.left, _⟩ :: ts => do
    let (e, ⟨.right, _⟩ :: tail) ← nested ts | none
    return (e, tail)
  | _ => none

-- Division binds more tightly than &&. Calls take precisely one expression.
private def expression (param : String) : Nat → Parse
  | 0 => fun _ => none
  | n+1 =>
    let base := atom param (expression param n)
    let product := chain (fun | .divide => true | _ => false) .quotient base
    chain (fun | .conj => true | _ => false) .shortAnd product

private def declaration (ts : Input) : Option (Decl × Input) := do
  let (exported, ts) := match ts with
    | ⟨.exported, _⟩ :: tail => (true, tail)
    | _ => (false, ts)
  let ⟨.fn, _⟩ :: ⟨.name name, _⟩ :: ⟨.left, _⟩ :: ⟨.name param, _⟩ ::
      ⟨.colon, _⟩ :: ⟨.bigint, _⟩ :: ⟨.right, _⟩ :: ⟨.colon, _⟩ :: ⟨.bigint, _⟩ ::
      ⟨.start, _⟩ :: ⟨.ret, _⟩ :: t :: rest := ts | none
  -- A line terminator after return would insert a semicolon in JavaScript.
  guard (!t.line)
  let (body, ⟨.semi, _⟩ :: ⟨.stop, _⟩ :: tail) ←
    expression param (rest.length + 2) (t :: rest) | none
  return (⟨exported, name, param, body⟩, tail)

private def all : Nat → Input → Option (List Decl)
  | _, [] => some []
  | 0, _ => none
  | n+1, ts => do
    let (d, tail) ← declaration ts
    return d :: (← all n tail)

def parse (text : String) : Option (List Decl) := do
  let ts ← tokenize [] false text.utf8ByteSize (JsProof.bytes text)
  guard (!ts.isEmpty)
  all ts.length ts

end Reader

-- Static closure of the TS fragment is checked before running either side.
-- Bindings are unique and every named call refers to an earlier definition.
private def scopedCalls (known : List String) : Expr → Bool
  | .arg | .big _ => true
  | .quotient x y | .shortAnd x y => scopedCalls known x && scopedCalls known y
  | .call f actual => (known.any fun k => decide (k = f)) && scopedCalls known actual

private def closed (known : List String) : List Decl → Bool
  | [] => true
  | d :: ds =>
    !(known.any fun k => decide (k = d.name)) &&
    scopedCalls known d.body && closed (d.name :: known) ds

def read (text : String) : Option (List Decl) := do
  let ds ← Reader.parse text
  guard (closed [] ds)
  return ds

/-- Compare the parsed TS operator tree, after type erasure, to the actual
    JS tree. Only a reference to the parameter and direct calls to previous
    declarations are supported. JS source offsets never change execution. -/
def Expr.agrees (known : List String) (param : String) : Expr → JsProof.Expr → Bool
  | .arg, .var x _ => decide (x = param)
  | .big n, .lit (.big (.ofNat m)) => decide (m = n)
  | .quotient a b, .bin .div l r | .shortAnd a b, .bin .andOp l r =>
    a.agrees known param l && b.agrees known param r
  | .call f x, .call g _ [y] =>
    (decide (g = f) && (known.any fun s => decide (f = s))) && x.agrees known param y
  | _, _ => false

def unaryBigint : List JsProof.Kind → Bool
  | [.bigint] => true
  | _ => false

def align (known : List String) : List Decl → JsProof.Program → Bool
  | [], [] => true
  | d :: ds, f :: fs =>
    decide (d.name = f.name) && decide (d.exported = f.exported) &&
    decide (f.params = [d.param]) && unaryBigint f.domain &&
    d.body.agrees known d.param f.body && align (d.name :: known) ds fs
  | _, _ => false

def check (ts : String) (p : JsProof.Program) : Bool :=
  match read ts with
  | none => false
  | some ds => align [] ds p

def Corresponds (ts : String) (p : JsProof.Program) : Prop := check ts p = true

theorem corresponds_iff {ts p} :
    Corresponds ts p ↔ ∃ ds, read ts = some ds ∧ align [] ds p = true := by
  unfold Corresponds check
  cases read ts with
  | none =>
    constructor
    · intro h; contradiction
    · rintro ⟨_, h, _⟩; contradiction
  | some ds =>
    constructor
    · exact fun h => ⟨ds, rfl, h⟩
    · rintro ⟨other, eq, h⟩
      cases Option.some.inj eq
      exact h

end TypedErasure
