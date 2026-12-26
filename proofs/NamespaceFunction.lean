import NamespaceRuntime

namespace ECMA.Namespaces
open Source

/- The type checker and parser validate the source languages separately.
   The proof reader accepts explicit bigint signatures, one return per
   body, and a strict comparison with the last formal in each _ensures.
   Unsupported target or value expressions are rejected in full. -/
namespace Reader

def name (x : Ident) : Bool :=
  Effect.Reader.binding x && x.all (· < 128) && !Effect.throws.isSuffixOf x &&
    !["__proto__", "module", "exports", "require"].any (fun n => x == letters n)

-- The emitter uses parent.child || (parent.child = {}). An inherited
-- property must not become a namespace object through that short circuit.
def spaceName (x : Ident) : Bool :=
  name x && !Effect.specName x &&
    !["constructor","toString","valueOf","hasOwnProperty","isPrototypeOf","propertyIsEnumerable",
      "toLocaleString","__defineGetter__","__defineSetter__","__lookupGetter__","__lookupSetter__"].any
        (fun n => x == letters n)

def path : Scalar.Expr → Option (List Ident)
  | .var x => do _root_.guard (name x); return [x]
  | .field parent x => do _root_.guard (name x); return (← path parent) ++ [x]
  | .grouped p => path p
  | _ => none

def operator : Scalar.Binary → Option Operator
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | _ => none

mutual
  def expression : Scalar.Expr → Option Expr
    | .var x => do _root_.guard (name x); return .variable x
    | .big n => some (.literal n)
    | .grouped e => expression e
    | .neg e => do return .binary .sub (.literal 0) (← expression e)
    | .binary op l r => do return .binary (← operator op) (← expression l) (← expression r)
    | .call target args => do return .call (← path target) (← arguments args)
    | _ => none

  def arguments : Scalar.Expr → Option Arguments
    | .argsNil => some .nil
    | .argsCons x xs => do return .cons (← expression x) (← arguments xs)
    | _ => none
end

def parameters (typed : Bool) (items : List Item) : Option (List Ident) := do
  if items.isEmpty then return []
  let fields := items.splitOnP (Item.atCode 44)
  let args := if fields.getLast?.any List.isEmpty then fields.dropLast else fields
  let params ← args.mapM fun p => match p with
    | [.word x] => do _root_.guard (!typed && name x); return x
    | [.word x,.punct 58,.word ty] => do
      _root_.guard (typed && name x && ty == letters "bigint")
      return x
    | _ => none
  _root_.guard (decide params.Nodup)
  return params

def returned (limit : Nat) (items : List Item) : Option Scalar.Expr := do
  let .word kw :: tokens := items | none
  _root_.guard (kw == letters "return")
  let (value,tail) ← Scalar.parse limit 1 tokens
  match tail with
  | [] | [.punct 59] => return value
  | _ => none

def function (typed : Bool) (limit : Nat) (id : Ident) (items : List Item) :
    Option (Function × List Item) := do
  _root_.guard (name id)
  let .group 40 args :: rest := items | none
  let params ← parameters typed args
  let spec := Effect.ensures.isSuffixOf id
  let rest ← if typed then do
      let .punct 58 :: .word ty :: tail := rest | none
      _root_.guard (ty == letters (if spec then "boolean" else "bigint"))
      some tail
    else some rest
  let .group 123 block :: tail := rest | none
  let expr ← returned limit block
  if spec then
    let result ← params.getLast?
    let .binary .eq left right := expr.ungroup | none
    let .var x := left.ungroup | none
    _root_.guard (x == result)
    return (⟨params.dropLast,some result,← expression right⟩,tail)
  return (⟨params,none,← expression expr⟩,tail)

def tokens (text : List Nat) : Option (List Item) := do
  _root_.guard (!text.any fun c => c == 0x85 || c == 0x200b || c == 92)
  group [] [] (← lex text)

end Reader

end ECMA.Namespaces
