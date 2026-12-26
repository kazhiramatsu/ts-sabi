import ScalarKinds
import BigToken
import Quoted

/- Read closed scalar functions from the same grouped tokens used for
   module coverage. An unsupported expression or unconsumed token rejects
   this derivation. Fuel bounds parsing only, never program inputs. -/
namespace Source.Scalar

inductive Binary where
  | orOp | andOp | eq | ne | lt | gt | le | ge | add | sub | mul | div | rem
  | looseEq | looseNe | coalesce
  | bitAnd | bitOr | bitXor | shl | shr | ushr | power
  deriving DecidableEq

def Binary.precedence : Binary → Nat
  | .orOp | .coalesce => 2
  | .andOp => 3
  | .bitOr => 4
  | .bitXor => 5
  | .bitAnd => 6
  | .eq | .ne | .looseEq | .looseNe => 7
  | .lt | .gt | .le | .ge => 8
  | .shl | .shr | .ushr => 9
  | .add | .sub => 10
  | .mul | .div | .rem => 11
  | .power => 12

-- Shared with the optional async-function reader for await operands.
def unaryPrecedence := Binary.power.precedence + 1

inductive Expr where
  | var (name : List Nat)
  | bool (b : Bool)
  | big (n : Nat)
  | num (rank : Nat)
  | natural (rank index : Nat)
  | grouped (inner : Expr)
  | access (receiver key : Expr)
  | str (value : List UInt16)
  | pos (x : Expr)
  | neg (x : Expr)
  | numericUpdate (up : Bool) (x : Expr)
  | numericValue (x : Expr)
  | voided (x : Expr)
  | comma (first last : Expr)
  | not (x : Expr)
  | bitNot (x : Expr)
  | binary (op : Binary) (left right : Expr)
  | branch (condition yes no : Expr)
  | bind (assignment : Bool) (name : List Nat) (init body : Expr)
  | field (receiver : Expr) (name : List Nat)
  | call (target args : Expr)
  | argsNil
  | argsCons (value rest : Expr)
  | typeOf (value : Expr)
  | typeIs (positive : Bool) (tag : List UInt16) (value : Expr)
  | returned (expected : Kind) (value : Expr)
  | array (args : Expr)
  | spread (value : Expr)
  | callback (param position : List Nat) (body : Expr)
  | callback3 (first second third : List Nat) (body : Expr)
  | iterate (indexed : Bool) (acc item : List Nat) (init values step : Expr)
  | search (indexed : Bool) (item array : List Nat) (test hit miss : Expr)
  | switchOn (result : Kind) (test arms fallback : Expr)
  | object (properties : Expr)
  | property (name : List Nat) (value : Expr)
  deriving DecidableEq

def Expr.ungroup : Expr → Expr
  | .grouped x => x.ungroup
  | x => x

private def comparison (op : Binary) (l r : Expr) : Expr :=
  if op == .eq || op == .ne then
    match l.ungroup, r.ungroup with
    | .typeOf x, .str tag | .str tag, .typeOf x => .typeIs (op == .eq) tag x.ungroup
    | _, _ => .binary op l r
  else .binary op l r

private def nextOp : List Item → Option (Binary × List Item)
  | .punct 63 :: .punct 63 :: ts => some (.coalesce, ts)
  | .equal false true :: ts => some (.looseEq, ts)
  | .equal false false :: ts => some (.looseNe, ts)
  | .orOp :: ts => some (.orOp, ts)
  | .andOp :: ts => some (.andOp, ts)
  | .equal true true :: ts => some (.eq, ts)
  | .equal true false :: ts => some (.ne, ts)
  | .punct 38 :: ts => some (.bitAnd, ts)
  | .punct 124 :: ts => some (.bitOr, ts)
  | .punct 94 :: ts => some (.bitXor, ts)
  | .punct 42 :: .punct 42 :: ts => some (.power, ts)
  | .punct 60 :: .punct 60 :: ts => some (.shl, ts)
  | .punct 62 :: .punct 62 :: .punct 62 :: ts => some (.ushr, ts)
  | .punct 62 :: .punct 62 :: ts => some (.shr, ts)
  | .punct 60 :: .punct 61 :: ts => some (.le, ts)
  | .punct 62 :: .punct 61 :: ts => some (.ge, ts)
  | .punct 60 :: ts => some (.lt, ts)
  | .punct 62 :: ts => some (.gt, ts)
  | .punct 43 :: ts => some (.add, ts)
  | .punct 45 :: ts => some (.sub, ts)
  | .punct 42 :: ts => some (.mul, ts)
  | .punct 47 :: ts => some (.div, ts)
  | .punct 37 :: ts => some (.rem, ts)
  | _ => none

abbrev Parser := Nat → List Item → Option (Expr × List Item)

private def complete (parse : Parser) (ts : List Item) : Option Expr := do
  let (expr, []) ← parse 1 ts | none
  some expr

-- Commas have the lowest precedence. A binding initializer, arrow body
-- or individual argument still requires an AssignmentExpression.
private def expression (parse : Parser) (ts : List Item) : Option Expr := do
  let (expr, []) ← parse 0 ts | none
  some expr

-- Commas inside parentheses, brackets and braces are already grouped.
-- A final comma ends the list. A missing element in the middle is invalid.
private def items (part : List Item → Option Expr) (ts : List Item) : Option Expr := do
  if ts.isEmpty then return .argsNil
  let parts := ts.splitOnP (Item.atCode 44)
  let parts := if parts.getLast?.any List.isEmpty then parts.dropLast else parts
  let args ← parts.mapM part
  some (args.foldr Expr.argsCons .argsNil)

private def arg (parse : Parser) : List Item → Option Expr
  | .word x :: .arrow :: body
  | .group 40 [.word x] :: .arrow :: body => (complete parse body).map (.callback x [])
  | .group 40 [.word x, .punct 44, .word i] :: .arrow :: body =>
    (complete parse body).map (.callback x i)
  | .group 40 [.word a, .punct 44, .word x, .punct 44, .word i] :: .arrow :: body =>
    (complete parse body).map (.callback3 a x i)
  | ts => complete parse ts

private def piece (parse : Parser) : List Item → Option Expr
  | .punct 46 :: .punct 46 :: .punct 46 :: rest => (complete parse rest).map .spread
  | ts => complete parse ts

private def property (parse : Parser) : List Item → Option Expr
  | [.word name] => some (.property name (.var name))
  | .word name :: .punct 58 :: value => (complete parse value).map (.property name)
  | _ => none

private def atom (parse : Parser) : List Item → Option (Expr × List Item)
  | .word w :: ts => do
    if w == letters "void" then
      let (e, rest) ← parse unaryPrecedence ts
      return (.voided e, rest)
    if w == letters "typeof" then
      let (e, rest) ← parse unaryPrecedence ts
      return (.typeOf e, rest)
    if w == letters "true" then return (.bool true, ts)
    if w == letters "false" then return (.bool false, ts)
    if numberHead w then
      if w.getLast? == some 110 then return (.big (← bigint w), ts)
      let rank ← Numeral.read w
      -- Only an unparenthesized plain decimal index uses the Nat rule.
      if let some k := Numeral.digits 10 w then
        if k < 4294967296 then return (.natural rank k, ts)
      return (.num rank, ts)
    some (.var w, ts)
  | .group 123 inner :: ts => do some (.object (← items (property parse) inner), ts)
  | .group 91 inner :: ts => do some (.array (← items (piece parse) inner), ts)
  | .quoted raw :: ts => do some (.str (← decode raw), ts)
  | .group 40 inner :: ts => do
    let value ← expression parse inner
    -- Parentheses directly around erased type syntax disappear during
    -- emission. Parse the whole enclosed expression before removing them.
    match inner.getLast?, inner.head? with
    | some (.group 1 []), _ | some (.group 2 []), _ | _, some (.group 3 []) =>
      some (value, ts)
    | _, _ => some (.grouped value, ts)
  | .punct 43 :: ts => do
    let (e, rest) ← parse unaryPrecedence ts
    some (.pos e, rest)
  | .punct 45 :: ts => do
    let (e, rest) ← parse unaryPrecedence ts
    some (.neg e, rest)
  | .punct 126 :: ts => do
    let (e, rest) ← parse unaryPrecedence ts
    some (.bitNot e, rest)
  | .group 3 [] :: ts => do
    -- A prefix assertion has unary precedence and does not cast at runtime.
    parse unaryPrecedence ts
  | .punct 33 :: ts | .group 1 [] :: ts => do
    let (e, rest) ← parse unaryPrecedence ts
    some (.not e, rest)
  | _ => none

-- A private delimiter marks the start of a chain. Source.group only
-- constructs parentheses, brackets and braces, never a group numbered 0.
-- Keep this pass specific to the typed scalar reader. Other readers,
-- including the independent JS evaluator, have their own grammars.
private def simpleType (w : List Nat) : Bool :=
  ["bigint", "number", "string", "boolean", "object", "undefined", "unknown",
    "never", "any", "const"].any (fun name => w == letters name)

-- Do not consume just the first word of an intersection, union, indexed
-- access, generic, qualified or conditional type. A value-level operator
-- following an assertion can always be disambiguated with parentheses.
private def typeEnd : List Item → Bool
  | .punct 38 :: _ | .punct 124 :: _ | .punct 46 :: _
  | .punct 60 :: _ | .group 91 _ :: _ => false
  | .word w :: _ => w != letters "extends"
  | _ => true

-- Postfix ! cannot cross a line break. Token grouping discards trivia,
-- so keep prefix parsing but withhold the postfix extension whenever a
-- bang could be line-initial. A preceding block comment may hide a line
-- break, and may itself follow one. The conservative check is used only
-- when a file contains an actual standalone ! token.
def postfixSafe (line star : Bool) : List Nat → Bool
  | [] => true
  | 33 :: 61 :: rest => postfixSafe false false rest
  | 33 :: rest => !line && postfixSafe false false rest
  | c :: rest =>
    let next := if space c then line || lineEnd c else star && c == 47
    postfixSafe next (c == 42) rest

-- Virtual delimiter codes cannot be produced by Source.group. JavaScript
-- only enables the optional-chain marker. Keep the type syntax in the
-- token stream until its precedence has been accounted for.
private def markSyntax (typed allowPostfix : Bool) : Nat → List Item → Option (List Item)
  | _, [] => some []
  | 0, _ => none
  | _ + 1, .word [] :: _ => none
  | fuel + 1, .punct 63 :: .punct 46 :: rest => do
    return .group 0 [] :: (← markSyntax typed allowPostfix fuel rest)
  | fuel + 1, .punct 33 :: rest => do
    return (if typed && allowPostfix then .group 1 [] else .punct 33) :: (← markSyntax typed allowPostfix fuel rest)
  | fuel + 1, .word op :: .word ty :: rest => do
    if typed && (op == letters "as" || op == letters "satisfies") && simpleType ty then
      guard (typeEnd rest)
      return .group 2 [] :: (← markSyntax typed allowPostfix fuel rest)
    return .word op :: (← markSyntax typed allowPostfix fuel (.word ty :: rest))
  | fuel + 1, .punct 60 :: .word ty :: .punct 62 :: rest => do
    if typed && simpleType ty then
      return .group 3 [] :: (← markSyntax typed allowPostfix fuel rest)
    return .punct 60 :: (← markSyntax typed allowPostfix fuel (.word ty :: .punct 62 :: rest))
  | fuel + 1, .group opening items :: rest => do
    guard (opening == 40 || opening == 91 || opening == 123)
    let inner ← markSyntax typed allowPostfix fuel items
    return .group opening inner :: (← markSyntax typed allowPostfix fuel rest)
  | fuel + 1, item :: rest => do
    return item :: (← markSyntax typed allowPostfix fuel rest)

-- The empty name is unavailable to source identifiers. In a chain,
-- bind stores the checked string receiver and an empty field denotes a
-- numeric property access whose miss produces undefined. Arguments and
-- keys start their own expression, so nested chains cannot capture it.
private def chainIndex (parse : Parser) (base : Expr) (key : List Item) : Option Expr := do
  return .call (.field base []) (.argsCons (← complete parse key) .argsNil)

private def knownTextMethod (name : List Nat) : Bool :=
  ["charAt", "charCodeAt", "codePointAt", "at", "slice", "substring", "concat",
    "includes", "startsWith", "endsWith", "indexOf", "lastIndexOf"].any fun s =>
      name == letters s

-- Consume the complete unparenthesized suffix before other operators.
-- Optional invocation of a supported method retains its receiver. The
-- method itself is present under the unmodified built-in assumptions.
private def optionalChain (parse : Parser) :
    Nat → Expr → List Item → Option (Expr × List Item)
  | 0, _, _ => none
  | fuel + 1, left, .group 1 [] :: rest =>
    optionalChain parse fuel left rest
  | fuel + 1, left, .group 0 [] :: .group 40 args :: rest => do
    let .field _ name := left | none
    guard (knownTextMethod name)
    optionalChain parse fuel (.call left (← items (arg parse) args)) rest
  | fuel + 1, left, .group 0 [] :: next :: rest => do
    let start ← match next with
      | .word name => some (Expr.field (.var []) name)
      | .group 91 key => chainIndex parse (.var []) key
      | _ => none
    let (body, tail) ← optionalChain parse fuel start rest
    return (.bind false [] left body, tail)
  | _ + 1, _, [.group 0 []] => none
  | fuel + 1, left, .punct 46 :: .word field :: rest =>
    optionalChain parse fuel (.field left field) rest
  | fuel + 1, left, .group 91 key :: rest => do
    optionalChain parse fuel (← chainIndex parse left key) rest
  | fuel + 1, left, .group 40 args :: rest => do
    optionalChain parse fuel (.call left (← items (arg parse) args)) rest
  | _ + 1, left, rest => some (left, rest)

-- Binary operators associate left. The conditional operator associates
-- right and has a lower precedence than every supported binary operator.
private def tail (parse : Parser) (minimum : Nat) :
    Nat → Expr → List Item → Option (Expr × List Item)
  | 0, _, _ => none
  | fuel + 1, left, .group 1 [] :: rest =>
    tail parse minimum fuel left rest
  | fuel + 1, left, .group 2 [] :: rest =>
    if minimum ≤ Binary.lt.precedence then tail parse minimum fuel left rest
    else some (left, .group 2 [] :: rest)
  | fuel + 1, left, .group 0 [] :: rest => do
    let (chain, rest) ← optionalChain parse (fuel + 1) left (.group 0 [] :: rest)
    tail parse minimum fuel chain rest
  | fuel + 1, left, .punct 46 :: .word field :: rest =>
    tail parse minimum fuel (.field left field) rest
  | fuel + 1, left, .group 91 inner :: rest => do
    tail parse minimum fuel (.access left (← expression parse inner)) rest
  | fuel + 1, left, .group 40 inner :: rest => do
    tail parse minimum fuel (.call left (← items (arg parse) inner)) rest
  | fuel + 1, left, ts => do
    if minimum == 0 then
      if let .punct 44 :: rest := ts then
        let (next, rest) ← parse 1 rest
        return ← tail parse minimum fuel (.comma left next) rest
    if minimum ≤ 1 && !(ts[1]?.any (Item.atCode 63)) then
      if let .punct 63 :: rest := ts then
        let (yes, .punct 58 :: after) ← parse 1 rest | none
        let (no, rest) ← parse 1 after
        return ← tail parse minimum fuel (.branch left yes no) rest
    let some (op, after) := nextOp ts | return (left, ts)
    if op.precedence < minimum then return (left, ts)
    -- Exponentiation associates right and its left operand must not
    -- be an unparenthesized unary expression.
    if op == .power then
      match left with
      | .pos _ | .neg _ | .not _ | .bitNot _ | .typeOf _ | .voided _ => return ← none
      | _ => pure ()
    let (right, rest) ← parse (if op == .power then op.precedence else op.precedence + 1) after
    tail parse minimum fuel (comparison op left right) rest

def parse : Nat → Parser
  | 0, _, _ => none
  | fuel + 1, minimum, ts => do
    let (e, rest) ← atom (parse fuel) ts
    tail (parse fuel) minimum (fuel + 1) e rest

private def endStmt : List Item → List Item
  | .punct 59 :: ts => ts
  | ts => ts

-- A step used as a complete expression only updates an initialized
-- local. No reference or update escapes the lexical binding.
private def stepping : List Item → Option (List Nat × Bool)
  | [.word n, .increment] | [.increment, .word n] => some (n,true)
  | [.word n, .decrement] | [.decrement, .word n] => some (n,false)
  | _ => none

private structure StepValue where
  name : List Nat
  isPostfix : Bool
  up : Bool
  rest : List Item

private def stepValue (writable : List (List Nat)) (items : List Item) : Option StepValue := do
  guard (!writable.isEmpty)
  let first :: second :: rest := items | none
  let (name,up) ← stepping [first,second]
  guard (writable.contains name)
  let isPostfix := match first with | .word _ => true | _ => false
  match rest with
  | [] | .punct 59 :: _ => some ⟨name,isPostfix,up,endStmt rest⟩
  | _ => none

private def readReturn (result : Kind) (fuel : Nat) (ts : List Item)
    (writable : List (List Nat) := []) : Option (Expr × List Item) := do
  let .word kw :: items := ts | none
  guard (kw == letters "return")
  if let some s := stepValue writable items then
    -- There is no subsequent read of the updated local on this path.
    let x := Expr.var s.name
    return (.returned result (if s.isPostfix then .numericValue x else .numericUpdate s.up x),s.rest)
  let (e, rest) ← parse fuel 0 items
  some (.returned result e, endStmt rest)

private def arm (result : Kind) (fuel : Nat) (writable : List (List Nat)) (block : List Item → Option Expr) :
    List Item → Option (Expr × List Item)
  | .group 123 items :: rest => do some (← block items, rest)
  | ts => readReturn result fuel ts writable

private def increment (i : List Nat) : List Item → Bool
  | [.word j, .increment] | [.increment, .word j]
  | [.word j, .punct 43, .punct 61, .word [49]] => i == j
  | [.word j, .punct 61, .word k, .punct 43, .word [49]] => i == j && i == k
  | _ => false

-- The Boolean distinguishes an index binding from a direct element
-- binding. Keep the distinction in the syntax witness and interpreter.
def loopHeader : List Item → Option (Bool × List Nat × List Nat)
  | [.word c, .word item, .word ofName, .word arr] => do
    guard (c == letters "const" && ofName == letters "of" && item != arr)
    some (false, item, arr)
  | .word decl :: .word i :: .punct 61 :: .word [48] :: .punct 59 ::
      .word test :: .punct 60 :: .word arr :: .punct 46 :: .word len :: .punct 59 :: update => do
    guard (decl == letters "let" && test == i && len == letters "length" && arr != i &&
      increment i update)
    some (true, i, arr)
  | _ => none

-- A return inside the iteration leaves the whole function. The fallback
-- must be a single final return, outside the scope of the iteration.
private def search (result : Kind) (fuel : Nat) (items : List Item) : Option Expr := do
  let .group 40 header :: .group 123 loop :: rest := items | none
  let (indexed, item, array) ← loopHeader header
  let .word kw :: .group 40 condition :: thenArm := loop | none
  guard (kw == letters "if")
  let test ← expression (parse fuel) condition
  let yes := match thenArm with | [.group 123 body] => body | _ => thenArm
  let (hit, []) ← readReturn result fuel yes | none
  let (miss, []) ← readReturn result fuel rest | none
  some (.search indexed item array test hit miss)

-- Reuse the return boundary for an annotated initializer. It fixes the
-- target for object and array literals and checks the stored union tag.
def initializer (types : Aliases) (fuel : Nat) : List Item → Option (Expr × List Item)
  | .punct 61 :: init => parse fuel 1 init
  | .punct 58 :: ts => do
    let (ty, rest) := ts.span (fun t => !t.atCode 61)
    let .punct 61 :: init := rest | none
    let k ← readKind types fuel ty
    let (e, after) ← parse fuel 1 init
    some (.returned k e, after)
  | _ => none

-- Parse the whole right operand first. For example, a -= b - c
-- assigns a - (b - c). The assignment target is always the local state.
private def update (acc : List Nat) (fuel : Nat) (assignment : List Item) : Option Expr := do
  if let some (name, up) := stepping assignment then
    guard (name == acc)
    return .numericUpdate up (.var name)
  let .word lhs :: rest := assignment | none
  guard (lhs == acc)
  let (combine, rhs) ← match rest with
    | .punct 61 :: ts => some (id, ts)
    | .punct 43 :: .punct 61 :: ts => some (Expr.binary .add (.var acc), ts)
    | .punct 45 :: .punct 61 :: ts => some (Expr.binary .sub (.var acc), ts)
    | .punct 42 :: .punct 61 :: ts => some (Expr.binary .mul (.var acc), ts)
    | .punct 47 :: .punct 61 :: ts => some (Expr.binary .div (.var acc), ts)
    | .punct 37 :: .punct 61 :: ts => some (Expr.binary .rem (.var acc), ts)
    | .punct 38 :: .punct 61 :: ts => some (Expr.binary .bitAnd (.var acc), ts)
    | .punct 124 :: .punct 61 :: ts => some (Expr.binary .bitOr (.var acc), ts)
    | .punct 94 :: .punct 61 :: ts => some (Expr.binary .bitXor (.var acc), ts)
    | .punct 60 :: .punct 60 :: .punct 61 :: ts => some (Expr.binary .shl (.var acc), ts)
    | .punct 62 :: .punct 62 :: .punct 61 :: ts => some (Expr.binary .shr (.var acc), ts)
    | .punct 62 :: .punct 62 :: .punct 62 :: .punct 61 :: ts => some (Expr.binary .ushr (.var acc), ts)
    | .punct 42 :: .punct 42 :: .punct 61 :: ts => some (Expr.binary .power (.var acc), ts)
    | .punct 63 :: .punct 63 :: .punct 61 :: ts => some (Expr.binary .coalesce (.var acc), ts)
    | .andOp :: .punct 61 :: ts => some (Expr.binary .andOp (.var acc), ts)
    | .orOp :: .punct 61 :: ts => some (Expr.binary .orOp (.var acc), ts)
    | _ => none
  let (value, after) ← parse fuel 1 rhs
  guard (endStmt after).isEmpty
  some (combine value)

private def loopArm (acc : List Nat) (allowContinue : Bool) (fuel : Nat) (xs : List Item) :
    Option (Option Expr × List Item) := do
  let (body, rest) := match xs with
    | .group 123 inner :: tail => (inner, tail)
    | _ =>
      let (first, tail) := xs.span (fun t => !(Item.atCode 59 t))
      (first, endStmt tail)
  if let .word kw :: more := body then
    if kw == letters "continue" && (endStmt more).isEmpty then
      guard allowContinue
      return (none, rest)
  some (some (← update acc fuel body), rest)

-- Bind each intermediate state exactly once. An explicit reassignment
-- reuses the type of the accumulator. A local const has its own type and
-- an eager initializer even if the value never appears in a later step.
private def loopStep (types : Aliases) (acc : List Nat) (allowContinue : Bool) : Nat → List Item → Option Expr
  | 0, _ => none
  | fuel + 1, .word kw :: rest => do
    if kw == letters "const" then
      let .word name :: init := rest | none
      guard (name != acc)
      let (value, tail) ← initializer types fuel init
      let body ← loopStep types acc allowContinue fuel (endStmt tail)
      return .bind false name value body
    if kw == acc then
      let (rhs, after) := rest.span (fun t => !(Item.atCode 59 t))
      let value ← update acc fuel (.word kw :: rhs)
      let tail := endStmt after
      if tail.isEmpty then return value
      let body ← loopStep types acc allowContinue fuel tail
      return .bind true acc value body
    guard (kw == letters "if")
    let .group 40 test :: statements := rest | none
    let cond ← expression (parse fuel) test
    let (yes, tail) ← loopArm acc allowContinue fuel statements
    let no ← if tail.isEmpty then some none else do
      let .word name :: more := tail | none
      if name == letters "else" then
        let (other, []) ← loopArm acc allowContinue fuel more | none
        pure other
      else
        guard yes.isNone
        pure (some (← loopStep types acc allowContinue fuel tail))
    guard (yes.isSome || no.isSome)
    some (.branch cond (yes.getD (.var acc)) (no.getD (.var acc)))
  | _, _ => none

private def beforeIncrement : Item → Bool
  | .group 123 _ | .punct 59 => true
  | _ => false

-- Both let declarations must precede the while. Its last statement is
-- an unconditional unit increment. A continue could bypass this statement.
private def countedWhile (types : Aliases) (result : Kind) (fuel : Nat)
    (first : List Nat) (initial : Expr) (items : List Item) : Option Expr := do
  let .word second :: .punct 61 :: start := items | none
  let (value, rest) ← parse fuel 1 start
  let .word kw :: .group 40 [.word i, .punct 60, .word arr, .punct 46, .word len] ::
      .group 123 body :: tail := endStmt rest | none
  guard (kw == letters "while" && len == letters "length" &&
    first != second && arr != first && arr != second)
  let (acc, seed) ← if i == first then do
      guard (initial == .natural 0 0)
      some (second, value)
    else do
      guard (i == second && value == .natural 0 0)
      some (first, initial)
  let (last, earlier) := (endStmt body.reverse).span (fun t => !beforeIncrement t)
  guard (increment i last.reverse)
  let step ← loopStep types acc false fuel earlier.reverse
  let (ret, []) ← readReturn result fuel tail | none
  let loop := Expr.iterate true acc i seed (.var arr) step
  let finalIndex := Expr.field (.var arr) (letters "length")
  some (.bind false acc loop (.bind false i finalIndex ret))

private def iteration (types : Aliases) (result : Kind) (fuel : Nat) (ts : List Item) : Option Expr := do
  let .word acc :: .punct 61 :: start := ts | none
  let (init, rest) ← parse fuel 1 start
  if let .word next :: items := endStmt rest then
    if next == letters "let" then return ← countedWhile types result fuel acc init items
  let .word kw :: .group 40 header :: .group 123 assignment :: tail := endStmt rest | none
  let (indexed, item, arr) ← loopHeader header
  guard (kw == letters "for" && acc != item && acc != arr)
  let step ← loopStep types acc true fuel assignment
  let (ret, []) ← readReturn result fuel tail | none
  let loop := Expr.iterate indexed acc item init (.var arr) step
  if ret == .returned result (.var acc) then return .returned result loop
  some (.bind false acc loop ret)

-- Each arm contains exactly one returning statement or block. The
-- fallback is either a final default clause or the rest of the block.
private def clauses (readArm : List Item → Option (Expr × List Item)) :
    Nat → List Item → Option (Expr × Option Expr)
  | _, [] => some (.argsNil, none)
  | fuel + 1, .word kw :: .quoted raw :: .punct 58 :: rest => do
    guard (kw == letters "case")
    let tag ← decode raw
    let (body, tail) ← readArm rest
    let (next, fallback) ← clauses readArm fuel tail
    some (.argsCons (.str tag) (.argsCons body next), fallback)
  | _, .word kw :: .punct 58 :: rest => do
    guard (kw == letters "default")
    let (body, []) ← readArm rest | none
    some (.argsNil, some body)
  | _, _ => none

private theorem span_preserves {α : Type} (p : α → Bool) (xs : List α) :
    (xs.span p).1 ++ (xs.span p).2 = xs := by
  suffices ∀ acc, (List.span.loop p xs acc).1 ++ (List.span.loop p xs acc).2 =
      acc.reverse ++ xs from this []
  induction xs with
  | nil => simp [List.span.loop]
  | cons x xs ih =>
    intro acc
    cases h : p x <;> simp [List.span.loop, h, ih]

theorem initializer_typed {types : Aliases} {fuel : Nat} {ts rest : List Item} {value : Expr}
    (read : initializer types fuel (.punct 58 :: ts) = some (value, rest)) :
    ∃ ty init k e, ts = ty ++ .punct 61 :: init ∧ readKind types fuel ty = some k ∧
      parse fuel 1 init = some (e, rest) ∧ value = .returned k e := by
  have all := span_preserves (fun t : Item => !t.atCode 61) ts
  rw [initializer] at read
  generalize ts.span (fun t => !t.atCode 61) = pair at all read
  obtain ⟨ty, after⟩ := pair
  dsimp only at all read
  split at read <;> try contradiction
  rename_i init
  obtain ⟨k, kind, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨e, tail⟩, expr, read⟩ := Option.bind_eq_some_iff.mp read
  cases read
  exact ⟨ty, init, k, e, all.symm, kind, expr, rfl⟩

private def stepInitializer (types : Aliases) (fuel : Nat) (writable : List (List Nat))
    (items : List Item) : Option (StepValue × Option Kind) := do
  let (ann,init) ← match items with
    | .punct 61 :: xs => some (none,xs)
    | .punct 58 :: xs => do
      let (ty,rest) := xs.span fun t => !t.atCode 61
      let .punct 61 :: rhs := rest | none
      some (some (← readKind types fuel ty),rhs)
    | _ => none
  return (← stepValue writable init,ann)

-- Only a previously initialized let in the current lexical scope can
-- be updated. Each branch finishes by returning or throwing, so no
-- writable binding escapes a block or needs a merge after an if.
private def statements (types : Aliases) (result : Kind) : Nat → List (List Nat) → List Item → Option Expr
  | 0, _, _ => none
  | fuel + 1, writable, .punct 59 :: ts => statements types result fuel writable ts
  | fuel + 1, writable, ts => do
    let kw := match ts with | .word name :: _ => name | _ => []
    let items := ts.tail
    if kw == letters "debugger" then
      let .punct 59 :: rest := items | none
      return ← statements types result fuel writable rest
    if kw == letters "return" then
      let (e, []) ← readReturn result fuel ts writable | none
      return e
    if kw == letters "let" then
      if let some loop := iteration types result fuel items then return loop
    if kw == letters "for" then return ← search result fuel items
    if kw == letters "const" || kw == letters "let" then
      let .word name :: init := items | none
      guard (!writable.contains name)
      let next := if kw == letters "let" then name :: writable else writable
      if let some (s,ann) := stepInitializer types fuel writable init then
        let body ← statements types result fuel next s.rest
        let x := Expr.var s.name
        let updated := Expr.numericUpdate s.up x
        let value := if s.isPostfix then Expr.numericValue x else x
        let value := match ann with | some k => Expr.returned k value | none => value
        if s.isPostfix then
          return .bind false name value (.bind true s.name updated body)
        return .bind true s.name updated (.bind false name value body)
      let (value, rest) ← initializer types fuel init
      let body ← statements types result fuel next (endStmt rest)
      return .bind false name value body
    if !writable.isEmpty then
      let (line, more) := ts.span fun t => !t.atCode 59
      let target := ((stepping line).map Prod.fst).getD kw
      if writable.contains target then
        if let some value := update target fuel line then
          let .punct 59 :: rest := more | none
          return .bind true target value (← statements types result fuel writable rest)
    if kw == letters "switch" then
      let .group 40 key :: .group 123 cases :: rest := items | none
      let test ← expression (parse fuel) key
      let (arms, fallback) ← clauses (arm result fuel writable (statements types result fuel writable)) fuel cases
      let last ← match fallback with
        | some body => if rest.isEmpty then some body else none
        | none => if rest.isEmpty then some .argsNil else statements types result fuel writable rest
      return .switchOn result test arms last
    if kw != letters "if" then
      let (first, .punct 59 :: rest) ← parse fuel 0 ts | none
      return .comma first (← statements types result fuel writable rest)
    let .group 40 cond :: rest := items | none
    let test ← expression (parse fuel) cond
    let (yes, rest) ← arm result fuel writable (statements types result fuel writable) rest
    let no ← if rest.head?.any (Item.named "else") then do
        let (no, []) ← arm result fuel writable (statements types result fuel writable) rest.tail | none
        some no
      else statements types result fuel writable rest
    some (.branch test yes no)

def block (types : Aliases) (result : Kind) (fuel : Nat) (items : List Item) : Option Expr :=
  statements types result fuel [] items

structure Function where
  params : List (List Nat × Kind)
  result : Kind
  body : Expr
  deriving DecidableEq

def readFunction (types : Aliases) (fuel : Nat) (e : Entry) (typed := true)
    (allowPostfix := false) : Option Function := do
  guard (!e.head.predicate)
  let params ← e.paramTypes.mapM (readKind types fuel)
  let result ← readKind types fuel e.result
  let source ← markSyntax typed allowPostfix fuel e.body
  let body ← match source with
    | [.group 123 items] => block types result.runtime fuel items
    | ts => (complete (parse fuel) ts).map (.returned result.runtime)
  some ⟨e.head.parameters.zip params, result, body⟩

end Source.Scalar
