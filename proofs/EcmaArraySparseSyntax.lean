import EcmaArraySparseFile
import AsyncRead
import EffectRead
import SourceTemplate

/- A closed grammar for a spread copy, literal writes, deletions and
   length changes. No statement can refer to the observation key, alias
   the output, mutate an input, or change a built-in. -/
namespace ECMA.Arrays.Sparse
open Source

namespace Reader

def binding (name : Ident) : Bool :=
  Effect.Reader.binding name && name != letters "Object"

private def token : Token → Bool
  | .word w =>
    !numberHead w || w == [48] || (w.head? != some 48 && w.all decimalDigit) ||
      AsyncFunctions.Reader.clean (.word w)
  | _ => true

-- Do not merge separated dots into a spread token.
private def contiguous : List Nat → Bool
  | [] => true
  | n :: rest => !(n == 46 && rest.head?.any space) && contiguous rest

def items (text : List Nat) : Option (List Item) := do
  _root_.guard (text.all fun c => c < 128 && ![0, 34, 35, 39, 47, 92, 96].contains c)
  _root_.guard (contiguous text)
  let raw ← Template.lex text
  _root_.guard (raw.all token)
  group [] [] raw

def parameters (typed : Bool) : List (List Item) → Option Parameters
  | [.word xs :: a, .word v :: b, .word i :: c] => do
    _root_.guard (binding xs && binding v && binding i && xs != v && xs != i && v != i)
    if typed then
      let [.punct 58, .word ro, .word elem, .group 91 []] := a | none
      let [.punct 58, .word elem2] := b | none
      let [.punct 58, .word num] := c | none
      _root_.guard (ro == letters "readonly" && elem == letters "bigint" &&
        elem2 == letters "bigint" && num == letters "number")
    else _root_.guard (a.isEmpty && b.isEmpty && c.isEmpty)
    return ⟨xs, v, i⟩
  | _ => none

def outputType (typed : Bool) (items : List Item) : Option (List Item) := do
  if !typed then return items
  let .punct 58 :: .group 40 [.word elem, .punct 124, .word undef] :: .group 91 [] :: rest :=
    items | none
  _root_.guard (elem == letters "bigint" && undef == letters "undefined")
  return rest

def fresh (p : Parameters) (name : Ident) : Bool :=
  binding name && name != p.array && name != p.value && name != p.index

private def literal (i : Nat) : Option Literal :=
  if h : i < NativeArray.limit then some ⟨i, h⟩ else none

private def natural : Scalar.Expr → Option Literal
  | .natural _ n => literal n
  | _ => none

private def input (p : Parameters) : Scalar.Expr → Option Input
  | .var name =>
    if name == p.value then some .supplied
    else if name == letters "undefined" then some .undef else none
  | .big n => some (.literal n)
  | .neg (.big n) => some (.literal (-(Int.ofNat n)))
  | _ => none

private def parsed (fuel : Nat) (items : List Item) : Option Scalar.Expr := do
  let (expr, []) ← Scalar.parse fuel 1 items | none
  return expr.ungroup

private def edit (fuel : Nat) (p : Parameters) (out : Ident) : List Item → Option Edit
  | [.word del, .word obj, .group 91 index] => do
    _root_.guard (del == letters "delete" && obj == out)
    return .erase (← natural (← parsed fuel index))
  | .word obj :: .group 91 index :: .punct 61 :: rhs => do
    _root_.guard (obj == out)
    return .write (← natural (← parsed fuel index)) (← input p (← parsed fuel rhs))
  | .word obj :: .punct 46 :: .word key :: .punct 61 :: rhs => do
    _root_.guard (obj == out && key == letters "length")
    return .length (← natural (← parsed fuel rhs))
  | _ => none

def body (typed : Bool) (fuel : Nat) (p : Parameters) (raw : List Item) :
    Option (Ident × List Edit) := do
  let (.word decl :: .word out :: init) :: rest := raw.splitOnP (Item.atCode 59) | none
  _root_.guard (decl == letters "const" && fresh p out)
  let [.punct 61, .group 91 [.punct 46, .punct 46, .punct 46, .word source]] ←
    outputType typed init | none
  _root_.guard (source == p.array)
  let statements := if rest.getLast?.any List.isEmpty then rest.dropLast else rest
  let [.word ret, .word obj] ← statements.getLast? | none
  _root_.guard (ret == letters "return" && obj == out && !statements.dropLast.isEmpty)
  return (out, ← statements.dropLast.mapM (edit fuel p out))

private def lengthOf (array : Ident) : Scalar.Expr → Bool
  | .field (.var name) key => name == array && key == letters "length"
  | _ => false

private def size (p : Parameters) (e : Scalar.Expr) : Option Size := do
  if lengthOf p.array e.ungroup then return .original
  if let some n := natural e.ungroup then return .literal n
  let .branch (.binary .lt left right) yes no := e.ungroup | none
  _root_.guard (lengthOf p.array left && lengthOf p.array no)
  let n ← natural right
  _root_.guard (natural yes == some n)
  return .atLeast n

private def has (array index : Ident) : Scalar.Expr → Bool
  | .call (.field (.var obj) key)
      (.argsCons (.var source) (.argsCons (.var position) .argsNil)) =>
    obj == letters "Object" && key == letters "hasOwn" && source == array && position == index
  | _ => false

private def reads (array index : Ident) : Scalar.Expr → Bool
  | .access (.var source) (.var position) => source == array && position == index
  | _ => false

private def retained (p : Parameters) (l r : Scalar.Expr) : Option Literal := do
  _root_.guard (has p.array p.index l.ungroup)
  let .binary .lt (.var i) n := r.ungroup | none
  _root_.guard (i == p.index)
  natural n.ungroup

private def test (p : Parameters) : Scalar.Expr → Option Test
  | .grouped e => test p e
  | .bool b => some (.constant b)
  | .binary .andOp l r => do
    if let some n := retained p l r then return .retained n
    return .and (← test p l) (← test p r)
  | .binary .orOp l r => do return .or (← test p l) (← test p r)
  | .not e => (test p e).map .not
  | .binary op (.var i) n => do
    _root_.guard (i == p.index && (op == .eq || op == .ne))
    let equal := Test.equal (← natural n.ungroup)
    return if op == .eq then equal else .not equal
  | e => if has p.array p.index e then some .own else none

private def expected (p : Parameters) : Scalar.Expr → Option Expected
  | .grouped e => expected p e
  | .branch c yes no => do return .branch (← test p c) (← expected p yes) (← expected p no)
  | e => if reads p.array p.index e then some .old else (input p e).map .input

def contract (fuel : Nat) (p : Parameters) (result : Ident) (raw : List Item) : Option Contract := do
  let .word ret :: rhs := raw | none
  _root_.guard (ret == letters "return")
  let (expr, tail) ← Scalar.parse fuel 1 rhs
  match tail with
  | [] | [.punct 59] => pure ()
  | _ => none
  let .binary .andOp first last := expr.ungroup | none
  let .binary .andOp one two := first.ungroup | none
  let .binary .eq length width := one.ungroup | none
  let .binary .eq own presence := two.ungroup | none
  let .binary .eq item value := last.ungroup | none
  _root_.guard (lengthOf result length.ungroup && has result p.index own.ungroup &&
    reads result p.index item.ungroup)
  return ⟨← size p width, ← test p presence, ← expected p value⟩

end Reader
end ECMA.Arrays.Sparse
