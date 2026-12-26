import ScalarTerms
import Text
import Slice
import Locate
import Membership
import ArrayMembership
import TextSearch
import TextBoundary
import LastIndex
import TextUnit
import CodePoint
import ScalarOptional

/- Keep native lengths as natural numbers for the exact comparisons and
   conversions used in the fragment. A dynamic subscript can still fail.
   A string subscript addresses a single UTF-16 code unit. -/
namespace Source.Scalar
variable {ρ α : Type}

structure Sequence (ρ : Type) where
  element : Type
  term : ρ → Term (List element)

def Typed.sequence : Typed ρ → Option (Sequence ρ)
  | .str t => some ⟨UInt16, t⟩
  | .array e t => some ⟨e.carrier, t⟩
  | _ => none

def Sequence.size (xs : Sequence ρ) : Typed ρ :=
  .num fun s => Term.unary (xs.term s) (fun v => JSNumber.fromBig (Int.ofNat v.length))

def Sequence.count (xs : Sequence ρ) : Typed ρ :=
  .big fun s => Term.unary (xs.term s) (fun v => Int.ofNat v.length)

def Binary.comparison : Binary → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

def Binary.reverse : Binary → Binary
  | .lt => .gt
  | .gt => .lt
  | .le => .ge
  | .ge => .le
  | op => op

def Binary.natTest (x y : Nat) : Binary → Bool
  | .eq => decide (x = y)
  | .ne => decide (x ≠ y)
  | .lt => decide (x < y)
  | .gt => decide (x > y)
  | .le => decide (x ≤ y)
  | .ge => decide (x ≥ y)
  | _ => false

theorem Binary.reversed (x y : Nat) (op : Binary) :
    op.reverse.natTest x y = op.natTest y x := by
  cases op <;> simp [reverse, natTest, eq_comm]

def Binary.numberTest (x : JSNumber) (n : Nat) : Binary → Bool
  | .eq => x.equalLength n
  | .ne => !(x.equalLength n)
  | .lt => x.before n
  | .gt => !x.isNaN && !(x.before n || x.equalLength n)
  | .le => x.before n || x.equalLength n
  | .ge => !x.isNaN && !(x.before n)
  | _ => false

def compareSizes (op : Binary) (x y : Sequence ρ) : Typed ρ :=
  .bool fun s => Term.binary (x.term s) (y.term s) fun a b => op.natTest a.length b.length

def compareKey (op : Binary) (lengthFirst : Bool) (xs : Sequence ρ) (key : Expr)
    (value : Typed ρ) : Option (Typed ρ) := do
  let .num t := value | none
  let test := if lengthFirst then op.reverse else op
  if let .natural _ n := key then
    return .bool fun s => Term.unary (xs.term s) fun v => test.natTest n v.length
  if lengthFirst then
    return .bool fun s => Term.binary (xs.term s) (t s) fun v x => test.numberTest x v.length
  else
    return .bool fun s => Term.binary (t s) (xs.term s) fun x v => test.numberTest x v.length

def subscript [Inhabited α] (xs : Term (List α)) (receiver key : Expr) (i : Term JSNumber) :
    Term α :=
  match receiver, key with
  | _, .natural _ n => Term.atIndex xs n
  | .var x, .binary .sub (.field (.var y) k) (.natural _ n) =>
    if x == y && k == letters "length" then Term.fromEnd xs n else Term.byNumber xs i
  | _, _ => Term.byNumber xs i

def access (receiver key : Expr) : Typed ρ → Typed ρ → Option (Typed ρ)
  | .array e xs, .num i =>
    some (e.wrap fun s => subscript (xs s) receiver key (i s))
  | .str xs, .num i =>
    some (.str fun s => Term.unary (subscript (xs s) receiver key (i s)) JSText.unit)
  | _, _ => none

private def offsetArg (fallback : Offset) : Option (Typed ρ) → Option (ρ → Term Offset)
  | none => some fun _ => Term.ret fallback
  | some (.num i) => some fun s => Term.unary (i s) JSNumber.offset
  | some (.union ⟨.undef, []⟩ t) => some fun s => Term.unary (t s) (fun _ => fallback)
  | _ => none

def sliceCall (args : List (Typed ρ)) (t : ρ → Term (List α))
    (method : List α → Offset → Offset → List α) : Option (ρ → Term (List α)) := do
  guard (args.length ≤ 2)
  let a ← offsetArg (.integer 0) args[0]?
  let b ← offsetArg .above args[1]?
  some fun s => Term.bind (t s) fun xs => Term.binary (a s) (b s) (method xs)

open Primitive

structure PrimitiveOps (α : Type) where
  tag : Atom
  box : α → Value
  strict : α → α → Bool
  includes : List α → α → Bool

def Element.ops : (e : Element) → Option (PrimitiveOps e.carrier)
  | .big => some ⟨.big, .big, (· == ·), fun xs t => xs.any fun x => x == t⟩
  | .bool => some ⟨.bool, .bool, (· == ·), fun xs t => xs.any fun x => x == t⟩
  | .str => some ⟨.str, .str, (· == ·), fun xs t => xs.any fun x => x == t⟩
  | .num => some ⟨.num, .num, JSNumber.eq, JSNumber.includes⟩
  | .record _ => none

def Element.optional (e : Element) (t : ρ → Term (Option e.carrier)) : Option (Typed ρ) := do
  let operations ← e.ops
  some (.union ⟨operations.tag, [.undef]⟩ fun s =>
    Term.unary (t s) (fun hit => match hit with | some x => operations.box x | none => .undef))

theorem Element.option_tag (e : Element) (operations : PrimitiveOps e.carrier)
    (h : e.ops = some operations) (hit : Option e.carrier) :
    (match hit with | some x => operations.box x | none => Value.undef).tag ∈
      [operations.tag, .undef] := by
  cases e <;> rw [ops] at h <;> cases h <;> cases hit <;> simp

def arrayMethod (e : Element) (t : ρ → Term (List e.carrier)) (field : List Nat)
    (args : List (Typed ρ)) : Option (Typed ρ) := do
  if field == letters "slice" then return .array e (← sliceCall args t Offset.slice)
  if let [x, start] := args then
    let operations ← e.ops
    let value ← e.extract x
    let pos ← offsetArg (.integer 0) (some start)
    if field == letters "includes" then
      return .bool fun s => Term.includesFrom operations.includes (t s) (value s) (pos s)
    guard (field == letters "indexOf")
    return .num fun s => Term.indexOfFrom operations.strict (t s) (value s) (pos s)
  let [x] := args | none
  if field == letters "at" then
    let .num pos := x | none
    return ← e.optional fun s => Term.binary (t s) (pos s) (fun xs i => Offset.at? xs i.offset)
  let operations ← e.ops
  let value ← e.extract x
  if field == letters "includes" then
    return .bool fun s => Term.binary (t s) (value s) operations.includes
  guard (field == letters "indexOf")
  some (.num fun s => Term.bind (t s) fun xs => Term.bind (value s) fun needle =>
    Term.findIndex (fun item => Term.ret (operations.strict item needle)) xs)

-- String.prototype.concat evaluates the receiver and every argument
-- before joining them. Delay the capacity check until the last argument
-- so an earlier oversized prefix cannot mask a later argument fault.
-- A template issues one such call per substitution, in source order.
def concatTextArgs (first : Term JSText.Units) : List (Term JSText.Units) → Term JSText.Units
  | [] => first
  | x :: rest =>
    if rest.isEmpty then Term.concatText first x
    else concatTextArgs (Term.append first x) rest

def method (receiver : Typed ρ) (field : List Nat) (args : List (Typed ρ)) : Option (Typed ρ) := do
  if let .array e t := receiver then return ← arrayMethod e t field args
  let .str t := receiver | none
  if field.isEmpty then
    let [.num key] := args | none
    return optionalUnit fun s => Term.binary (t s) (key s) unitAtIndex?
  if field == letters "concat" then
    let parts ← args.mapM (fun x => Element.str.extract x)
    return .str fun s => concatTextArgs (t s) (parts.map fun part => part s)
  if field == letters "codePointAt" then
    let [.num pos] := args | none
    return ← Element.num.optional fun s =>
      Term.binary (t s) (pos s) JSText.codePointAt
  if field == letters "charAt" || field == letters "charCodeAt" then
    let [.num pos] := args | none
    if field == letters "charAt" then
      return .str fun s => Term.binary (t s) (pos s) JSText.charAt
    return .num fun s => Term.binary (t s) (pos s) JSText.charCodeAt
  if field == letters "slice" then return .str (← sliceCall args t Offset.slice)
  if field == letters "substring" then return .str (← sliceCall args t Offset.substring)
  if field == letters "at" then
    let [.num pos] := args | none
    return optionalUnit fun s =>
      Term.binary (t s) (pos s) (fun xs i => (Offset.at? xs i.offset).map JSText.unit)
  if field == letters "lastIndexOf" then
    let .str p :: rest := args | none
    let pos : ρ → Term Offset ← match rest with
      | [] => some fun _ => Term.ret .above
      | [.num i] => some fun s => Term.unary (i s) JSNumber.lastOffset
      | [.union ⟨.undef, []⟩ t] => some fun s => Term.unary (t s) (fun _ => Offset.above)
      | _ => none
    return .num fun s => Term.textLastIndexOf (t s) (p s) (pos s)
  if field == letters "indexOf" || (field == letters "includes" && args.length == 2) then
    let .str p :: rest := args | none
    guard (rest.length ≤ 1)
    let pos ← offsetArg (.integer 0) rest[0]?
    if field == letters "includes" then
      return .bool fun s => Term.textIncludes (t s) (p s) (pos s)
    return .num fun s => Term.textIndexOf (t s) (p s) (pos s)
  if let [.str p, pos] := args then
    if field == letters "startsWith" then
      let start ← offsetArg (.integer 0) (some pos)
      return .bool fun s => Term.textStartsWith (t s) (p s) (start s)
    guard (field == letters "endsWith")
    let stop ← offsetArg .above (some pos)
    return .bool fun s => Term.textEndsWith (t s) (p s) (stop s)
  let [.str p] := args | none
  let op ← if field == letters "startsWith" then some JSText.startsWith
    else if field == letters "endsWith" then some JSText.endsWith
    else if field == letters "includes" then some JSText.includes
    else none
  some (.bool fun s => Term.binary (t s) (p s) op)

end Source.Scalar
