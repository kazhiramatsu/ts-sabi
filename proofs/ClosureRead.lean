import ClosureCode

/- The checked module has an optional private factory, a single exported
   bigint function and a bigint postcondition. No free globals are read.
   The only property calls are the standard function methods, assumed
   unmodified. The factory and each returned ordinary function are strict.
   Both texts are decoded independently, even the erased this parameter. -/
namespace ECMA.Closures
open Source
open AsyncFunctions (Arithmetic)

namespace Reader

private def lineOK (line : List Nat) : Bool :=
  AsyncFunctions.Reader.safeLine line && (line.dropWhile space).take 2 != letters "=>"

private def contiguous : List Nat → Bool
  | [] => true
  | c :: cs =>
    !([42,43,45,60,62].contains c && cs.head?.any space && (cs.dropWhile space).head? == some 61) &&
      contiguous cs

private def scalar (fuel : Nat) (items : List Item) : Option Scalar.Expr := do
  let (e, []) ← Scalar.parse fuel 1 items | none
  return e

private def arithmetic (fuel : Nat) (names : List Ident) (items : List Item) : Option Arithmetic := do
  AsyncFunctions.Reader.arithmetic names (← scalar fuel items)

private def params (typed self : Bool) (items : List Item) : Option (List Ident) := do
  if items.isEmpty then return []
  let args := items.splitOnP (Item.atCode 44)
  let labels := match args with
    | [.word name, .punct 58, .word ty] :: tail =>
      if typed && self && name == letters "this" && ty == letters "bigint" then tail else args
    | _ => args
  let names ← labels.mapM (AsyncFunctions.Reader.parameter typed)
  _root_.guard names.Nodup
  return names

private def resultType (typed : Bool) (items : List Item) : Option (List Item) := do
  if !typed then return items
  let .punct 58 :: .word t :: rest := items | none
  _root_.guard (t == letters "bigint")
  return rest

private def optionalType (typed : Bool) (items : List Item) : Option (List Item) :=
  resultType (typed && items.head?.any (Item.atCode 58)) items

private def statements (items : List Item) : Option (List (List Item)) := do
  let some (.punct 59) := items.getLast? | none
  return items.dropLast.splitOnP (Item.atCode 59)

private def init (typed : Bool) (names : List Ident) (items : List Item) :
    Option (Ident × Bool × List Item) := do
  let .word kw :: .word name :: rest := items | none
  _root_.guard (kw == letters "const" || kw == letters "let")
  _root_.guard (Effect.Reader.binding name && !names.contains name)
  let .punct 61 :: value ← optionalType typed rest | none
  return (name,kw == letters "let",value)

private def assignment (fuel : Nat) (names writable : List Ident) (items : List Item) :
    Option Assignment := do
  let .word name :: rest := items | none
  _root_.guard (writable.contains name)
  match rest with
  | .punct 61 :: value => return ⟨name,← arithmetic fuel names value⟩
  | .punct op :: .punct 61 :: value =>
    let rhs ← arithmetic fuel names value
    if op == 43 then return ⟨name,.add (.var name) rhs⟩
    if op == 45 then return ⟨name,.sub (.var name) rhs⟩
    if op == 42 then return ⟨name,.mul (.var name) rhs⟩
    none
  | _ => none

private def body (fuel : Nat) (names writable : List Ident) (kind : Mode)
    (labels : List Ident) (items : List Item) : Option Lambda := do
  let env := labels ++ letters "this" :: names
  let lines ← statements items
  let some (.word kw :: value) := lines.getLast? | none
  _root_.guard (kw == letters "return" || kw == letters "throw")
  let writes ← lines.dropLast.mapM (assignment fuel env (labels ++ writable))
  return ⟨kind,labels,writes,← arithmetic fuel env value,kw == letters "throw"⟩

private def lambda (typed : Bool) (fuel : Nat) (names writable : List Ident)
    (items : List Item) : Option Lambda := do
  if let .word f :: .group 40 labels :: rest := items then
    _root_.guard (f == letters "function")
    let args ← params typed true labels
    let [.group 123 lines] ← optionalType typed rest | none
    return ← body fuel names writable .strict args lines
  let (args,rest) ← match items with
    | .group 40 labels :: rest => do
      some (← params typed false labels,← optionalType typed rest)
    | .word label :: rest => do some ([← AsyncFunctions.Reader.parameter typed [.word label]],rest)
    | _ => none
  let .arrow :: value := rest | none
  if let [.group 123 lines] := value then
    return ← body fuel names writable .arrow args lines
  let result ← arithmetic fuel (args ++ letters "this" :: names) value
  return ⟨.arrow,args,[],result,false⟩

private def locals (typed : Bool) (fuel : Nat) (names writable : List Ident) :
    List (List Item) → Option (List Local × Lambda)
  | [(.word ret :: value)] => do
    _root_.guard (ret == letters "return")
    return ([],← lambda typed fuel names writable value)
  | line :: rest => do
    let (name,mutable,raw) ← init typed names line
    let value ← arithmetic fuel names raw
    let (more,fn) ← locals typed fuel (name :: names)
      (if mutable then name :: writable else writable) rest
    return (⟨name,mutable,value⟩ :: more,fn)
  | [] => none

private def factory (typed : Bool) (fuel : Nat) (items : List Item) :
    Option (Option Factory × List Item) := do
  if items.head?.any (Item.named "export") then return (none,items)
  let .word fn :: .word name :: .group 40 raw :: rest := items | none
  _root_.guard (fn == letters "function" && Effect.Reader.binding name && !Effect.specName name)
  let labels ← params typed true raw
  let (arity,rest) ← if typed then do
    let .punct 58 :: .group 40 args :: .arrow :: .word t :: tail := rest | none
    _root_.guard (t == letters "bigint")
    let expected ← params typed true args
    some (some expected.length,tail)
    else some (none,rest)
  let .group 123 block :: tail := rest | none
  let (decls,inner) ← locals typed fuel (letters "this" :: labels) labels (← statements block)
  _root_.guard (arity.all fun n => n == inner.params.length)
  return (some ⟨name,labels,decls,inner⟩,tail)

private def args (names : List Ident) : Scalar.Expr → Option (List Arithmetic)
  | .argsNil => some []
  | .argsCons x xs => do
    return (← AsyncFunctions.Reader.arithmetic names x) :: (← args names xs)
  | _ => none

private def receiver (names : List Ident) (e : Scalar.Expr) : Option Receiver := do
  match e.ungroup with
  | .var x =>
    if x == letters "null" then return .null
    if x == letters "undefined" then return .undefined
    return .value (← AsyncFunctions.Reader.arithmetic names e)
  | _ => return .value (← AsyncFunctions.Reader.arithmetic names e)

private def method (names : List Ident) (field : Ident) (argv : Scalar.Expr) : Option Link := do
  let .argsCons self rest := argv | none
  let thisArg ← receiver names self
  if field == letters "call" then return ⟨.call,thisArg,← args names rest⟩
  if field == letters "bind" then return ⟨.bind,thisArg,← args names rest⟩
  if field == letters "apply" then
    let .argsCons (.array entries) .argsNil := rest | none
    return ⟨.apply,thisArg,← args names entries⟩
  none

private def term (names : List Ident) : Scalar.Expr → Option Term
  | .grouped x => term names x
  | .var x => do _root_.guard (names.contains x); return .read x
  | .call (.field target field) argv => do
    return .invoke (← term names target) (← method names field argv)
  | .call target argv => do
    return .invoke (← term names target) ⟨.direct,.omitted,← args names argv⟩
  | .binary .add x y => do return .combine .add (← term names x) (← term names y)
  | .binary .sub x y => do return .combine .sub (← term names x) (← term names y)
  | .binary .mul x y => do return .combine .mul (← term names x) (← term names y)
  | x => do return .scalar (← AsyncFunctions.Reader.arithmetic names x)

private def value (typed : Bool) (fuel : Nat) (names writable : List Ident)
    (items : List Item) : Option Term := do
  if items.head?.any (Item.named "function") || items.any (fun i => i matches .arrow) then
    return .lambda (← lambda typed fuel names writable items)
  term names (← scalar fuel items)

private def script (typed : Bool) (fuel : Nat) (names writable : List Ident) :
    List (List Item) → Option Script
  | [(.word ret :: raw)] => do
    _root_.guard (ret == letters "return")
    return .ret (← term names (← scalar fuel raw))
  | line :: rest => do
    if line.head?.any (Item.named "let") || line.head?.any (Item.named "const") then
      let (name,mutable,raw) ← init typed names line
      let val ← value typed fuel names writable raw
      let next ← script typed fuel (name :: names) (if mutable then name :: writable else writable) rest
      return .declare name mutable val next
    return .assign (← assignment fuel names writable line) (← script typed fuel names writable rest)
  | [] => none

private def decode (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![34,35,39,47,92,96].contains c)
  _root_.guard (contiguous text && (text.splitOnP lineEnd).all lineOK)
  let tokens ← lex text
  _root_.guard (tokens.all AsyncFunctions.Reader.clean)
  let (producer,items) ← factory typed text.length (← group [] [] tokens)
  let .word pub :: .word fn :: .word name :: .group 40 params :: rest := items | none
  _root_.guard (pub == letters "export" && fn == letters "function" &&
    Effect.Reader.binding name && !Effect.specName name)
  let param ← AsyncFunctions.Reader.parameter typed params
  _root_.guard (producer.all fun f => f.name != name && f.name != param)
  let .group 123 main :: .word spec :: .word specName :: .group 40 raw :: rest ←
    resultType typed rest | none
  _root_.guard (spec == letters "function" && specName == name ++ Effect.ensures)
  let [x,y] := raw.splitOnP (Item.atCode 44) | none
  let postInput ← AsyncFunctions.Reader.parameter typed x
  let postResult ← AsyncFunctions.Reader.parameter typed y
  _root_.guard (postInput != postResult)
  let [.group 123 (.word ret :: values)] ← AsyncFunctions.Reader.annotation typed false rest | none
  _root_.guard (ret == letters "return")
  let (expr, [.punct 59]) ← Scalar.parse text.length 1 values | none
  let post ← AsyncFunctions.Reader.condition [postInput,postResult] expr
  let names := param :: (producer.map Factory.name).toList
  let code ← script typed text.length names [param] (← statements main)
  return ⟨producer,name,param,code,postInput,postResult,post⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let f ← decode typed text
  if f.post.names ⊆ [f.postInput,f.postResult] then some f else none

theorem closed {text : List Nat} {typed : Bool} {f : File} (h : read typed text = some f) :
    f.post.names ⊆ [f.postInput,f.postResult] := by
  obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp h
  split at later
  · cases later; assumption
  · contradiction

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) := readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

end ECMA.Closures
