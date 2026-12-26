import ObjectLocalSpec
import ObjectPostRead

namespace ECMA.Objects.Locals
open Source

namespace Reader

-- Preserve restrictions which cannot be recovered after grouping:
-- a private identifier is contiguous, a comparison cannot be split
-- before '=', and an arrow cannot start after a line terminator.
private def clean (line : Bool) : List Nat → Bool
  | [] => true
  | 61 :: 62 :: rest => !line && clean false rest
  | c :: rest =>
    c < 128 && ![34,39,47,92,96].contains c &&
    (c != 35 || rest.head?.any wordUnit) &&
    !([60,62].contains c && rest.head?.any space && (rest.dropWhile space).head? == some 61) &&
    clean (space c && (line || lineEnd c)) rest

private def number : Token → Bool
  | .word w => !numberHead w || w == letters "0n" ||
    (w.getLast? == some 110 && w.head? != some 48 && w.dropLast.all decimalDigit)
  | _ => true

def items (text : List Nat) : Option (List Item) := do
  _root_.guard (clean false text)
  let tokens ← lex text
  _root_.guard (tokens.all number)
  group [] [] tokens

def binding (id : Ident) :=
  Effect.Reader.binding id && id != letters "Object" && id != letters "Proxy"

def annotation (typed : Bool) (ty : String) (terms : List Item) : Option (List Item) := do
  if !typed then return terms
  let .punct 58 :: .word kind :: rest := terms | none
  _root_.guard (kind == letters ty)
  some rest

def parameter (typed : Bool) (args : List Item) : Option Ident := do
  let .word id :: _ := args | none
  _root_.guard (binding id && Post.parameter typed id "bigint" args)
  some id

def optionalArg (typed : Bool) (args : List Item) : Option (Option Ident) :=
  if args.isEmpty then some none else (parameter typed args).map some

def scalar (fuel : Nat) (raw : List Item) : Option Scalar.Expr := do
  let (e, []) ← Scalar.parse fuel 1 raw | none
  return e

-- The value slot can denote the postcondition result, or the proxy
-- target's own field. Neither is available in an initializer.
structure Scope where
  input : Option Ident := none
  target : Option Ident := none
  post : Bool := false

def arithmetic (env : Scope) : Scalar.Expr → Option Expr
  | .grouped e => arithmetic env e
  | .var id => do
    if some id == env.input then return .input
    _root_.guard (env.post && id == letters "result")
    return .value
  | .field receiver field => do
    let .var id := receiver.ungroup | none
    _root_.guard (some id == env.target && field == letters "value")
    return .value
  | .big n => some (.lit n)
  | .neg e => do
    let a ← arithmetic env e
    match a with
    | .lit n => return .lit (-n)
    | _ => return .scale (-1) a
  | .binary op l r => do
    let a ← arithmetic env l
    let b ← arithmetic env r
    match op, a, b with
    | .add, _, _ => some (.add a b)
    | .sub, _, _ => some (.sub a b)
    | .mul, .lit n, _ => some (.scale n b)
    | .mul, _, .lit n => some (.scale n a)
    | _, _, _ => none
  | _ => none

def term (fuel : Nat) (input : Option Ident) (raw : List Item) : Option Expr := do
  arithmetic {input} (← scalar fuel raw)

private def clauses (env : Scope) : Scalar.Expr → Option (List Clause)
  | .grouped e => clauses env e
  | .binary .andOp l r => do return (← clauses env l) ++ (← clauses env r)
  | .binary op l r => do
    let a ← arithmetic env l
    let b ← arithmetic env r
    match op with
    | .eq => some [.equal (.sub a b)]
    | .le => some [.atMost (.sub a b)]
    | .ge => some [.atMost (.sub b a)]
    | .lt => some [.atMost (.add (.sub a b) (.lit 1))]
    | .gt => some [.atMost (.add (.sub b a) (.lit 1))]
    | _ => none
  | _ => none

private def signature (typed : Bool) (input : Option Ident) (params : List Item) : Bool :=
  let result := letters "result"
  match input, params.splitOnP (Item.atCode 44) with
  | none, [r] => Post.parameter typed result "bigint" r
  | some name, [arg, r] =>
    Post.parameter typed name "bigint" arg && Post.parameter typed result "bigint" r
  | _, _ => false

structure Entry where
  name : Ident
  input : Option Ident
  code : List Item
  post : List Clause

def entry (typed : Bool) (fuel : Nat) (raw : List Item) : Option Entry := do
  let .word pub :: .word kw :: .word name :: .group 40 args :: next := raw | none
  _root_.guard (pub == letters "export" && kw == letters "function" && binding name)
  let input ← optionalArg typed args
  _root_.guard (input != some (letters "result"))
  let .group 123 code :: .word fn :: .word predName :: .group 40 params :: rest
    ← annotation typed "bigint" next | none
  _root_.guard (fn == kw && predName == name ++ letters "_ensures" && signature typed input params)
  let [.group 123 (.word ret :: terms)] ← annotation typed "boolean" rest | none
  _root_.guard (ret == letters "return")
  let (expression, [.punct 59]) ← Scalar.parse fuel 1 terms | none
  return ⟨name, input, code, ← clauses {input, post := true} expression⟩

private def field (fuel : Nat) (input : Option Ident) : List Item → Option Expr
  | [.word id] => do
    _root_.guard (id == letters "value" && input == some id)
    return .input
  | .word id :: .punct 58 :: expr => do
    _root_.guard (id == letters "value")
    term fuel input expr
  | _ => none

private def parent (fuel : Nat) (input : Option Ident) : List Item → Option (Option Expr)
  | [.word id] => do
    _root_.guard (id == letters "null")
    some none
  | [.group 123 body] => (field fuel input body).map some
  | _ => none

private def sameRead (id : Ident) : List Item → Bool
  | [.word ret, .word obj, .punct 46, .word k, .punct 59] =>
    ret == letters "return" && obj == id && k == letters "value"
  | _ => false

private def saved (fuel : Nat) (input : Option Ident) (raw : List Item) : Option Ordinary := do
  let .word kw :: .word id :: .punct 61 :: .group 123 obj :: .punct 59 :: rest := raw | none
  _root_.guard (kw == letters "const" && binding id && some id != input)
  let v ← field fuel input obj
  if sameRead id rest then return .literal (some id) v
  let .word owner :: .punct 46 :: .word fn :: .group 40 args :: .punct 59 :: tail := rest | none
  _root_.guard (owner == letters "Object" && fn == letters "setPrototypeOf" && sameRead id tail)
  let [[.word target], candidate] := args.splitOnP (Item.atCode 44) | none
  _root_.guard (target == id)
  return .change (some id) v (← parent fuel input candidate)

private def objectCall (fuel : Nat) (input : Option Ident) (method : Ident)
    (args : List Item) : Option Ordinary := do
  let [[.group 123 target], other] := args.splitOnP (Item.atCode 44) | none
  let own ← if target.isEmpty then some none else (field fuel input target).map some
  if method == letters "assign" then
    let [.group 123 src] := other | none
    return .assign own (← field fuel input src)
  _root_.guard (method == letters "setPrototypeOf")
  let candidate ← parent fuel input other
  match own, candidate with
  | some v, _ => some (.change none v candidate)
  | none, some v => some (.inheritValue v)
  | none, none => none

private def proxy (fuel : Nat) (input : Option Ident) (args : List Item) :
    Option Ordinary := do
  let [.group 123 target, .punct 44,
    .group 123 (.word trap :: .punct 58 :: arg :: .arrow :: code)] := args | none
  _root_.guard (trap == letters "get")
  let param ← match arg with
    | .group 40 [.word id] | .word id => some id
    | _ => none
  _root_.guard (binding param && some param != input)
  let body ← arithmetic {input, target := some param} (← scalar fuel code)
  return .proxy (← field fuel input target) param body

def ordinaryBody (fuel : Nat) (e : Entry) : Option Body := do
  if e.code.head?.any (Item.named "const") then
    return .ordinary (← saved fuel e.input e.code)
  let .word ret :: expr := e.code | none
  _root_.guard (ret == letters "return")
  match expr with
  | [.group 123 obj, .punct 46, .word k, .punct 59]
  | [.group 40 [.group 123 obj], .punct 46, .word k, .punct 59] =>
    _root_.guard (k == letters "value")
    return .ordinary (.literal none (← field fuel e.input obj))
  | [.word owner, .punct 46, .word method, .group 40 args, .punct 46, .word k, .punct 59] =>
    _root_.guard (owner == letters "Object" && k == letters "value")
    return .ordinary (← objectCall fuel e.input method args)
  | [.word kw, .word ctor, .group 40 args, .punct 46, .word k, .punct 59] =>
    _root_.guard (kw == letters "new" && ctor == letters "Proxy" && k == letters "value")
    return .ordinary (← proxy fuel e.input args)
  | _ => none

end Reader

end ECMA.Objects.Locals
