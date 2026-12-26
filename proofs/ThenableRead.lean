import ThenableExecution

/- Closed class thenables, optionally forwarded through a Proxy. The
   outer resolver accepts unknown, and the chained narrowing expression
   is checked verbatim. The sole assertion selects either fulfillment or
   rejection, so a rejection cannot silently satisfy a success contract.
   Source and output must supply every operation independently. -/
namespace ECMA.Thenables
open Source
open AsyncFunctions (Arithmetic Condition)

structure File where
  name : Ident
  program : Program
  expectsRejection : Bool
  postInput : Ident
  postResult : Ident
  post : Condition
  deriving DecidableEq

namespace Reader

private def same : Nat → Item → Item → Bool
  | 0,_,_ => false
  | n+1,.group a xs,.group b ys =>
    a == b && xs.length == ys.length && (xs.zip ys).all fun (x,y) => same n x y
  | _+1,.word x,.word y | _+1,.quoted x,.quoted y => x == y
  | _+1,.punct a,.punct b => a == b
  | _+1,.arrow,.arrow => true
  | _+1,.equal a b,.equal c d => a == c && b == d
  | _,_,_ => false

private def consume (literal : String) (items : List Item) : Option (List Item) := do
  let text := letters literal
  let pattern ← group [] [] (← lex text)
  _root_.guard (same (text.length+2) (.group 123 pattern)
    (.group 123 (items.take pattern.length)))
  return items.drop pattern.length

private def exactText (literal : String) (items : List Item) : Bool :=
  (consume literal items).any List.isEmpty

private def safeLine (line : List Nat) : Bool :=
  AsyncFunctions.Reader.safeLine line && (line.dropWhile space).take 2 != letters "=>"

private def argument (fuel : Nat) (items : List Item) : Option Arithmetic := do
  let (e,[]) ← Scalar.parse fuel 1 items | none
  AsyncFunctions.Reader.arithmetic [xName,logName] e

private def assignment (fuel : Nat) (items : List Item) :
    Option (Arithmetic × List Item) := do
  let (expr,.punct 59 :: tail) ← Scalar.parse fuel 1 (← consume "log=" items) | none
  let write ← AsyncFunctions.Reader.arithmetic [xName,logName] expr
  return (write,tail)

private def getterExit (typed : Bool) (fuel : Nat) (items : List Item) : Option Exit := do
  let rest ← consume "reject(x-1n);resolve(x-2n);" items
  if rest.head?.any (Item.named "throw") then
    let (expr,[.punct 59]) ← Scalar.parse fuel 1 (rest.drop 1) | none
    return .thrown (← AsyncFunctions.Reader.arithmetic [xName,logName] expr)
  let [.group 40 params,.group 123 body,.punct 59] ← consume "return function" rest | none
  _root_.guard (exactText (if typed then "this:Box,ok:(n:bigint)=>void,fail:(n:bigint)=>void"
                          else "ok,fail") params)
  let (write,.word first :: .group 40 args :: .punct 59 :: tail) ← assignment fuel body | none
  let rejecting := first == letters "fail"
  _root_.guard (rejecting || first == letters "ok")
  _root_.guard (exactText (if rejecting then "ok(x);throw x;" else "fail(x);throw x;") tail)
  return .callback write rejecting (← argument fuel args)

private def object (fuel : Nat) (items : List Item) :
    Option (Option Arithmetic × List Item) := do
  if items.head?.any (Item.named "Box") then
    return (none,← consume "Box();" items)
  let .group 40 args :: .punct 59 :: tail ← consume "Proxy" items | none
  let [.group 123 handler] ← consume "new Box()," args | none
  let [.group 123 trap] ← consume "get(obj,key,self)" handler | none
  let (write,rest) ← assignment fuel trap
  _root_.guard (exactText "reject(x);return Reflect.get(obj,key,self);" rest)
  return (some write,tail)

private def program (typed : Bool) (fuel : Nat) (items : List Item) : Option Program := do
  let .group 40 [.group 40 params,.arrow,.group 123 executor] :: .punct 59 :: rest ←
    consume (if typed then "let log=0n;const result=new Promise<unknown>"
                      else "let log=0n;const result=new Promise") items | none
  _root_.guard (exactText "resolve,reject" params)
  _root_.guard (exactText "return result.then(v=>typeof v===\"bigint\"?v:0n);" rest)
  let .group 123 box :: tail ← consume "class Box" executor | none
  let [.group 123 getter] ← consume "get then()" box | none
  let (write,body) ← assignment fuel getter
  let exit ← getterExit typed fuel body
  let init ← consume (if typed then "const value:Box=new" else "const value=new") tail
  let (proxy,later) ← object fuel init
  let (after,last) ← assignment fuel (← consume "resolve(value);" later)
  _root_.guard (exactText "reject(x);" last)
  return ⟨proxy,write,after,exit⟩

private def decode (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![35,39,47,92,96].contains c)
  _root_.guard (AsyncFunctions.Reader.contiguous text && (text.splitOnP lineEnd).all safeLine)
  let tokens ← lex text
  _root_.guard (tokens.all AsyncFunctions.Reader.clean)
  let .word pub :: .word fn :: .word name :: .group 40 params :: rest ← group [] [] tokens | none
  _root_.guard (pub == letters "export" && fn == letters "function" &&
    Effect.Reader.binding name && !Effect.specName name && !(letters "_rejects").isSuffixOf name &&
    !["Promise","Proxy","Reflect"].any (fun k => name == letters k))
  let param ← AsyncFunctions.Reader.parameter typed params
  _root_.guard (param == xName)
  let .group 123 body :: .word spec :: .word specName :: .group 40 args :: rest ←
    AsyncFunctions.Reader.annotation typed true rest | none
  let rejecting := specName == name ++ letters "_rejects"
  _root_.guard (spec == letters "function" && (rejecting || specName == name ++ Effect.ensures))
  let [x,y] := args.splitOnP (Item.atCode 44) | none
  let input ← AsyncFunctions.Reader.parameter typed x
  let result ← AsyncFunctions.Reader.parameter typed y
  _root_.guard (input != result)
  let [.group 123 (.word ret :: values)] ← AsyncFunctions.Reader.annotation typed false rest | none
  _root_.guard (ret == letters "return")
  let (expr, [.punct 59]) ← Scalar.parse text.length 1 values | none
  let post ← AsyncFunctions.Reader.condition [input,result] expr
  return ⟨name,← program typed text.length body,rejecting,input,result,post⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let f ← decode typed text
  if f.program.valid ∧ f.post.names ⊆ [f.postInput,f.postResult] then some f else none

theorem closed {typed : Bool} {text : List Nat} {f : File} (ok : read typed text = some f) :
    f.program.valid ∧ f.post.names ⊆ [f.postInput,f.postResult] := by
  obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp ok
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

theorem readPair_iff {ts js : List Nat} {f : File} :
    readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro accepted
    obtain ⟨a,source,rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨b,target,rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · subst b
      cases rest
      exact ⟨source,target⟩
    · contradiction
  · intro pair
    simp [readPair,pair.1,pair.2]

end ECMA.Thenables
