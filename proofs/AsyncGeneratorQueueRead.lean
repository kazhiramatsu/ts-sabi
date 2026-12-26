import AsyncGeneratorQueueLaws
import GeneratorYieldRead

/- A private generator, an exported synchronous queue builder, and a
   nonempty ordered _responses contract. The wrapper returns an array of
   promises. The contract receives an observer's settled results, not the
   wrapper's return object. Every index must be checked in order. -/
namespace ECMA.AsyncGenerators.Queued
open _root_.Source

namespace Reader

def annotation (typed : Bool) (outer : String) (tail : List Item) : Bool :=
  if !typed then tail.isEmpty else
  match tail with
  | [.punct 58,.word wrapper,.punct 60,.word result,.punct 60,.word a,.punct 44,.word b,
      .punct 62,.punct 62,.group 91 []] =>
    wrapper == letters outer && result == letters "IteratorResult" &&
      a == letters "bigint" && b == letters "bigint"
  | _ => false

def arithmetic (param : Ident) (fuel : Nat) (items : List Item) :
    Option AsyncFunctions.Arithmetic := do
  let (expr,[]) ← Scalar.parse fuel 1 items | none
  AsyncFunctions.Reader.arithmetic [param] expr

def call (cursor param : Ident) (fuel : Nat) (items : List Item) : Option Call := do
  let [.word self,.punct 46,.word method,.group 40 args] := items | none
  _root_.guard (self == cursor)
  if method == letters "next" then
    if args.isEmpty then return .next none
    return .next (some (← arithmetic param fuel args))
  if method == letters "return" then return .ret (← arithmetic param fuel args)
  _root_.guard (method == letters "throw")
  return .raise (← arithmetic param fuel args)

def number (n : Nat) := (Objects.Key.digits (n+1) n []).map UInt16.toNat

def payload (param : Ident) (fuel : Nat) (items : List Item) :
    Option (Option AsyncFunctions.Arithmetic) := do
  if let [.word value] := items then
    if value == letters "undefined" then return none
  return some (← arithmetic param fuel items)

def matchesIndex (result field : Ident) (index : Nat) (key : Ident) (name : String) (i : Ident) :=
  field == result && key == letters name && i == number index

def record (param result : Ident) (fuel index : Nat) (clauses : List (List Item)) :
    Option (Claim × List (List Item)) := do
  let [.word target,.group 91 [.word i],.punct 46,.word status,.equal true true,.quoted kind] ::
    rest := clauses | none
  _root_.guard (matchesIndex result target index status "status" i)
  if kind == letters "rejected" then
    let (.word obj :: .group 91 [.word j] :: .punct 46 :: .word reason :: .equal true true :: e) ::
      more := rest | none
    _root_.guard (matchesIndex result obj index reason "reason" j)
    return (.rejected (← payload param fuel e),more)
  _root_.guard (kind == letters "fulfilled")
  let [.word obj,.group 91 [.word j],.punct 46,.word val,.punct 46,.word done,
      .equal true true,.word flag] ::
    (.word item :: .group 91 [.word k] :: .punct 46 :: .word val2 :: .punct 46 ::
      .word value :: .equal true true :: e) :: more := rest | none
  _root_.guard (matchesIndex result obj index val "value" j &&
    matchesIndex result item index val2 "value" k && value == letters "value" &&
    done == letters "done" && (flag == letters "true" || flag == letters "false"))
  return (.fulfilled (flag == letters "true") (← payload param fuel e),more)

def records (param result : Ident) (fuel : Nat) :
    Nat → Nat → List (List Item) → Option (List Claim)
  | 0,_,[] => some []
  | 0,_,_ => none
  | n+1,i,clauses => do
    let (first,rest) ← record param result fuel i clauses
    return first :: (← records param result fuel n (i+1) rest)

def contract (param result : Ident) (fuel count : Nat) (items : List Item) :
    Option (List Claim) := do
  let .word ret :: .word obj :: .punct 46 :: .word length :: .equal true true ::
      .word n :: .andOp :: more := items | none
  let some (.punct 59) := more.getLast? | none
  _root_.guard (ret == letters "return" && obj == result && length == letters "length" &&
    n == number count)
  records param result fuel count 0 (more.dropLast.splitOnP fun | .andOp => true | _ => false)

private def parse (typed : Bool) (text : List Nat) : Option File := do
  let (first,rest) ← Generators.Yields.Reader.splitMain 0 [] text
  let gen ← Generators.Reader.readPrivateQueue typed first
  _root_.guard (rest.all (fun c => c < 128 && ![0,35,47,92,96].contains c) &&
    AsyncFunctions.Reader.contiguous rest && (rest.splitOnP lineEnd).all AsyncFunctions.Reader.safeLine)
  let tokens ← lex rest
  _root_.guard (tokens.all fun
    | .word w => w.all decimalDigit || AsyncFunctions.Reader.clean (.word w)
    | t => AsyncFunctions.Reader.clean t)
  let .word pub :: .word fn :: .word name :: .group 40 params :: tail ← group [] [] tokens | none
  let param ← AsyncFunctions.Reader.parameter typed params
  _root_.guard (pub == letters "export" && fn == letters "function" &&
    Effect.Reader.binding name && gen.name != name && gen.name != param &&
    !Effect.specName gen.name && !Effect.specName name && !(letters "_responses").isSuffixOf name)
  let (ann,body) := tail.span (fun | .group 123 _ => false | _ => true)
  _root_.guard (annotation typed "Promise" ann)
  let .group 123 [.word decl,.word cursor,.punct 61,.word producer,.group 40 [.word arg],.punct 59,
      .word ret,.group 91 commands,.punct 59] ::
    .word spec :: .word specName :: .group 40 args :: post := body | none
  _root_.guard (decl == letters "const" && Effect.Reader.binding cursor && cursor != param &&
    cursor != gen.name && producer == gen.name && arg == param && ret == letters "return" &&
    spec == letters "function" && specName == name ++ letters "_responses" && specName != gen.name)
  let calls ← (commands.splitOnP (Item.atCode 44)).mapM (call cursor param text.length)
  let (raw,other) := args.span (fun x => !x.atCode 44)
  let postInput ← AsyncFunctions.Reader.parameter typed raw
  let .punct 44 :: .word result :: ty := other | none
  _root_.guard (Effect.Reader.binding result && result != postInput &&
    annotation typed "PromiseSettledResult" ty)
  let [.group 123 claims] ← AsyncFunctions.Reader.annotation typed false post | none
  return ⟨gen,name,param,cursor,calls,postInput,result,
    ← contract postInput result text.length calls.length claims⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let f ← parse typed text
  if 0 < f.calls.length ∧ f.calls.length ≤ 4294967295 ∧ f.calls.length = f.post.length then
    some f
  else none

theorem shape {typed : Bool} {text : List Nat} {f : File} (accepted : read typed text = some f) :
    0 < f.calls.length ∧ f.calls.length ≤ 4294967295 ∧ f.calls.length = f.post.length := by
  obtain ⟨g,_,rest⟩ := Option.bind_eq_some_iff.mp accepted
  split at rest
  · cases rest
    assumption
  · contradiction

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) : Prop :=
  readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

theorem readPair_iff {ts js : List Nat} {f : File} :
    readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro found
    obtain ⟨a,source,rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨b,target,rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · subst b
      cases rest
      exact ⟨source,target⟩
    · contradiction
  · intro accepted
    simp [readPair,accepted.1,accepted.2]

end ECMA.AsyncGenerators.Queued
