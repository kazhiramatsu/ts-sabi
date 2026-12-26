import BlockRun
import AsyncRead

/- Both texts are parsed from their own tokens. Fuel bounds the parser
   only. Execution and proofs quantify over arbitrary bigint arguments.
   All embedded expressions are closed over the bindings in scope. -/
namespace ECMA.Blocks
open Source

structure Assertion where
  names : List Ident
  test : Term
  deriving DecidableEq

structure File where
  name : Ident
  params : List Ident
  body : Cmd
  post : Assertion
  onThrow : Option Assertion
  deriving DecidableEq

namespace Reader

private def term (names : List Ident) : Scalar.Expr → Option Term
  | .var x => do _root_.guard (names.contains x); some (.var x)
  | .bool b => some (.bool b)
  | .big n => some (.big n)
  | .grouped e => term names e
  | .neg e => (term names e).map (.una .neg)
  | .bitNot e => (term names e).map (.una .bitNot)
  | .not e => (term names e).map (.una .not)
  | .binary op l r => do
    _root_.guard (![.looseEq,.looseNe,.power,.shl,.shr,.ushr,.coalesce].contains op)
    some (.bin op (← term names l) (← term names r))
  | .branch c y n => do some (.cond (← term names c) (← term names y) (← term names n))
  | _ => none

private def expr (fuel : Nat) (names : List Ident) (items : List Item) : Option Term := do
  let (raw,[]) ← Scalar.parse fuel 1 items | none
  term names raw

private def statement (items : List Item) : Option (List Item × List Item) := do
  let head := items.takeWhile fun i => !i.atCode 59
  let .punct 59 :: rest := items.drop head.length | none
  some (head,rest)

private def compound : Nat → Option Scalar.Binary
  | 43 => some .add
  | 45 => some .sub
  | 42 => some .mul
  | 47 => some .div
  | 37 => some .rem
  | 38 => some .bitAnd
  | 124 => some .bitOr
  | 94 => some .bitXor
  | _ => none

private def simple (fuel : Nat) (names writable : List Ident) (items : List Item) :
    Option Cmd := do
  match items with
  | .word k :: rest =>
    if k == letters "return" || k == letters "throw" then
      return .action (if k == letters "return" then .ret else .raise) (← expr fuel names rest)
    if writable.contains k then
      match rest with
      | .punct 61 :: rhs => return .action (.assign k) (← expr fuel names rhs)
      | .punct op :: .punct 61 :: rhs =>
        return .action (.assign k) (.bin (← compound op) (.var k) (← expr fuel names rhs))
      | [.increment] => return .action (.assign k) (.bin .add (.var k) (.big 1))
      | [.decrement] => return .action (.assign k) (.bin .sub (.var k) (.big 1))
      | _ => pure ()
    return .action .discard (← expr fuel names items)
  | [.decrement,.word x] =>
    _root_.guard (writable.contains x)
    return .action (.assign x) (.bin .sub (.var x) (.big 1))
  | [.increment,.word x] =>
    _root_.guard (writable.contains x)
    return .action (.assign x) (.bin .add (.var x) (.big 1))
  | _ => return .action .discard (← expr fuel names items)

def append (head rest : Cmd) : Cmd :=
  match rest with
  | .skip => head
  | _ => .seq .next head rest

private def initializer (typed : Bool) : List Item → Option (List Item)
  | .punct 61 :: ts => some ts
  | .punct 58 :: .word ty :: .punct 61 :: ts => do
    _root_.guard (typed && ty == letters "bigint")
    some ts
  | _ => none

-- Local bindings are allocated only when their declaration executes.
-- An inner block cannot shadow an active name. Returning to the enclosing
-- block restores its list of visible names without undoing any writes.
private def block (typed : Bool) : Nat → List Ident → List Ident → List Item → Option Cmd
  | _, _, _, [] => some .skip
  | 0, _, _, _ => none
  | n+1, names, writable, items => do
    let go := block typed n names writable
    match items with
    | .punct 59 :: rest => return ← go rest
    | .group 123 body :: rest => return append (← go body) (← go rest)
    | .word k :: tail =>
      if k == letters "try" then
        let .group 123 main :: parts := tail | none
        let body ← go main
        let catches := parts.head?.any (Item.named "catch")
        let (handled,rest) ← if catches then do
            let .word _ :: .group 123 handler :: rest := parts | none
            some (Cmd.seq .handle body (← go handler),rest)
          else some (body,parts)
        if rest.head?.any (Item.named "finally") then
          let .word _ :: .group 123 cleanup :: more := rest | none
          return append (.seq .cleanup handled (← go cleanup)) (← go more)
        _root_.guard catches
        return append handled (← go rest)
      if k == letters "if" then
        let .group 40 guardItems :: .group 123 yes :: rest := tail | none
        let cond ← expr n names guardItems
        if rest.head?.any (Item.named "else") then
          let .word _ :: .group 123 no :: more := rest | none
          return append (.branch cond (← go yes) (← go no)) (← go more)
        return append (.branch cond (← go yes) .skip) (← go rest)
      if k == letters "const" || k == letters "let" then
        let .word x :: rest := tail | none
        _root_.guard (Effect.Reader.binding x && !names.contains x)
        let (rhs,more) ← statement (← initializer typed rest)
        let init ← expr n names rhs
        let mutableNames := if k == letters "let" then x :: writable else writable
        return append (.action (.assign x) init) (← block typed n (x :: names) mutableNames more)
      let (line,rest) ← statement items
      return append (← simple n names writable line) (← go rest)
    | _ =>
      let (line,rest) ← statement items
      return append (← simple n names writable line) (← go rest)

private def params (typed : Bool) (raw : List Item) : Option (List Ident) := do
  if raw.isEmpty then return []
  let labels ← (raw.splitOnP (Item.atCode 44)).mapM (AsyncFunctions.Reader.parameter typed)
  _root_.guard labels.Nodup
  return labels

private def annotation (typed : Bool) (expected : String) (raw : List Item) :
    Option (List Item) := do
  if !typed then return raw
  let .punct 58 :: .word label :: tail := raw | none
  _root_.guard (label == letters expected)
  return tail

private def assertion (typed : Bool) (fuel arity : Nat) (expected : Ident) (items : List Item) :
    Option (Assertion × List Item) := do
  let .word fn :: .word name :: .group 40 raw :: rest := items | none
  _root_.guard (fn == letters "function" && name == expected)
  let labels ← params typed raw
  _root_.guard (labels.length == arity+1)
  let .group 123 (.word ret :: values) :: tail ← annotation typed "boolean" rest | none
  _root_.guard (ret == letters "return")
  let (rhs,[]) ← statement values | none
  return (⟨labels,← expr fuel labels rhs⟩,tail)

-- Division is admitted. Comments are excluded here so line terminators
-- following throw cannot disappear before this reader checks them.
private def safe : List Nat → Bool
  | [] => true
  | c :: cs =>
    !([42,43,45,47,37,38,94,124,60,62].contains c && cs.head?.any space &&
      (cs.dropWhile space).head? == some 61) &&
    !(c == 47 && cs.head?.any (fun x => x == 47 || x == 42)) && safe cs

def read (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![0,34,35,39,92,96].contains c)
  _root_.guard (safe text && (text.splitOnP lineEnd).all AsyncFunctions.Reader.safeLine)
  let tokens ← lex text
  _root_.guard (tokens.all AsyncFunctions.Reader.clean)
  let .word pub :: .word fn :: .word name :: .group 40 raw :: rest ←
    group [] [] tokens | none
  _root_.guard (pub == letters "export" && fn == letters "function" &&
    Effect.Reader.binding name && !Effect.specName name)
  let labels ← params typed raw
  let .group 123 main :: rest ← annotation typed "bigint" rest | none
  let code ← block typed (text.length + 1) labels labels main
  let (post,rest) ← assertion typed text.length labels.length (name ++ Effect.ensures) rest
  let onThrow ← if rest.isEmpty then some none else do
    let (fail,[]) ← assertion typed text.length labels.length (name ++ Effect.throws) rest | none
    some (some fail)
  return ⟨name,labels,code,post,onThrow⟩

end Reader

def readTS := Reader.read true
def readJS := Reader.read false
def Corresponds (ts js : List Nat) (f : File) := readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

theorem readPair_iff {ts js : List Nat} {f : File} :
    readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro h
    obtain ⟨src,typed,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨dst,erased,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · subst dst
      cases h
      exact ⟨typed,erased⟩
    · contradiction
  · rintro ⟨typed,erased⟩
    simp [readPair,typed,erased]

end ECMA.Blocks
