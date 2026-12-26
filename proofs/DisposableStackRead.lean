import DisposableStackRun

/- Strict source pair for one async export using a fresh stack. The
   synchronous and asynchronous stack modes share the same contract
   shape. Async stacks allow either an async method or a sync fallback.
   Arrow bodies and reentrant disposal calls are present in both texts.
   Global constructors, Symbol, methods and prototypes are pristine. -/
namespace ECMA.DisposableStacks
open Source
open AsyncFunctions (Arithmetic Condition)
open AsyncIteration (xName logName eName localScope catchScope)
open AsyncUsing (bothScope)
open Resources (Method Code)

structure File where
  name : Ident
  program : Program
  expectsRejection : Bool
  postInput : Ident
  postResult : Ident
  post : Condition
  deriving DecidableEq

def captureScope := [xName,logName,valueName]

def Program.values (p : Program) : List (List Ident × Arithmetic) :=
  [([xName],p.initial),(localScope,p.resource.write),(localScope,p.capture),
   (captureScope,p.adopted.write),(localScope,p.deferred),(bothScope,p.both.body),
   (catchScope,p.single.body),(localScope,p.fallback)] ++
    (p.resource.fault.toList.map fun e => (localScope,e)) ++
    (p.adopted.fault.toList.map fun e => (captureScope,e))

def Program.valid (p : Program) := p.values.all fun (scope,e) => decide (e.names ⊆ scope)

def Program.Calculates (p : Program) :=
  ∀ scope e, (scope,e) ∈ p.values → ∀ s, Effect.Evaluates scope [] s e.expr (.ok (.big (e.eval s)))

theorem Program.calculates {p : Program} (valid : p.valid) : p.Calculates := by
  intro scope e mem s
  exact Effect.evaluate_sound (e.agrees s (of_decide_eq_true (List.all_eq_true.mp valid _ mem)))

namespace Reader
open AsyncIteration.Reader (statement assignment)
open AsyncUsing.Reader (handler)

private def safeLine (line : List Nat) : Bool :=
  AsyncFunctions.Reader.safeLine line && (line.dropWhile space).take 2 != letters "=>"

private def code (fuel : Nat) (names : List Ident) (items : List Item) : Option Code := do
  let (write,rest) ← assignment fuel names items
  if rest.isEmpty then return ⟨write,none⟩
  let .word action :: value := rest | none
  _root_.guard (action == letters "throw")
  let (fault,[]) ← statement fuel names value | none
  return ⟨write,some fault⟩

private def constructorCall (items : List Item) : Option (Bool × List Item) := do
  let .word kw :: .word name :: .punct 61 :: .word init :: .word ctor :: .group 40 [] ::
    .punct 59 :: tail := items | none
  let async := ctor == letters "AsyncDisposableStack"
  _root_.guard (kw == letters "const" && name == letters "stack" && init == letters "new" &&
    (async || ctor == letters "DisposableStack"))
  return (async,tail)

private def call (obj key : String) (items : List Item) : Option (List Item × List Item) := do
  let .word target :: .punct 46 :: .word method :: .group 40 args :: .punct 59 :: rest := items | none
  _root_.guard (target == letters obj && method == letters key)
  return (args,rest)

private def useLiteral (async : Bool) (fuel : Nat) (items : List Item) :
    Option (Method × Code × List Item) := do
  let ([.group 123 literal],tail) ← call "stack" "use" items | none
  let native := literal.head?.any (Item.named "async")
  let rest := if native then literal.drop 1 else literal
  let [.group 91 [.word sym,.punct 46,.word key],.group 40 [],.group 123 body] := rest | none
  _root_.guard (sym == letters "Symbol" && (!native || async) &&
    key == letters (if native then "asyncDispose" else "dispose"))
  let kind := if native then Method.async else if async then .fallback else .sync
  return (kind,← code fuel localScope body,tail)

private def arrow (async : Bool) (items : List Item) : Option (List Item × List Item) := do
  let modifier := items.head?.any (Item.named "async")
  _root_.guard (modifier == async)
  let [.group 40 params,.arrow,.group 123 body] := if modifier then items.drop 1 else items | none
  return (params,body)

private def adoption (async : Bool) (fuel : Nat) (items : List Item) :
    Option (Arithmetic × Code × List Item) := do
  let (args,tail) ← call "stack" "adopt" items
  let (e,.punct 44 :: rest) ← Scalar.parse fuel 1 args | none
  let capture ← AsyncFunctions.Reader.arithmetic localScope e
  let ([.word param],body) ← arrow async rest | none
  _root_.guard (param == valueName)
  return (capture,← code fuel captureScope body,tail)

private def checkFlags (both : Bool) (items : List Item) : Option (List Item) := do
  let .word kw :: .group 40 test :: .group 123 [.word raise,.word zero,.punct 59] :: rest :=
    items | none
  _root_.guard (kw == letters "if" && raise == letters "throw" && zero == letters "0n")
  let .punct 33 :: .word name :: .punct 46 :: .word key :: tail := test | none
  _root_.guard (key == letters "disposed")
  if both then
    let [.orOp,.word target,.punct 46,.word status] := tail | none
    _root_.guard (name == letters "stack" && target == letters "moved" && status == key)
  else _root_.guard (name == letters "moved" && tail.isEmpty)
  return rest

private def moveStack (items : List Item) : Option (List Item) := do
  let .word kw :: .word name :: .punct 61 :: rest := items | none
  _root_.guard (kw == letters "const" && name == letters "moved")
  let ([],tail) ← call "stack" "move" rest | none
  checkFlags true tail

private def disposal (async : Bool) (items : List Item) : Option (List Item) := do
  let awaited := items.head?.any (Item.named "await")
  _root_.guard (awaited == async)
  let method := if async then "disposeAsync" else "dispose"
  let ([],tail) ← call "moved" method (if awaited then items.drop 1 else items) | none
  return tail

private def deferred (async : Bool) (fuel : Nat) (items : List Item) :
    Option (Arithmetic × List Item) := do
  let (args,tail) ← call "moved" "defer" items
  let ([],body) ← arrow async args | none
  let rest ← disposal async (← checkFlags false body)
  let (write,[]) ← assignment fuel localScope rest | none
  return (write,tail)

private def program (typed : Bool) (fuel : Nat) (items : List Item) : Option Program := do
  let .word kw :: .word log :: .punct 61 :: rest := items | none
  _root_.guard (kw == letters "let" && log == logName)
  let (initial,rest) ← statement fuel [xName] rest
  let (async,rest) ← constructorCall rest
  let (kind,resource,rest) ← useLiteral async fuel rest
  let (capture,adopted,rest) ← adoption async fuel rest
  let (write,rest) ← deferred async fuel (← moveStack rest)
  let .word start :: .group 123 block :: .word caught :: .group 40 [.word error] ::
    .group 123 guardBody :: later := rest | none
  _root_.guard (start == letters "try" && caught == letters "catch" && error == eName)
  let [] ← disposal async block | none
  let (both,single) ← handler typed fuel guardBody
  let .word ret :: values ← disposal async later | none
  _root_.guard (ret == letters "return")
  let (fallback,[]) ← statement fuel localScope values | none
  return ⟨initial,kind,resource,capture,adopted,write,both,single,fallback⟩

private def decode (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![35,39,47,92,96].contains c)
  _root_.guard (AsyncFunctions.Reader.contiguous text && (text.splitOnP lineEnd).all safeLine)
  let tokens ← lex text
  _root_.guard (tokens.all AsyncFunctions.Reader.clean)
  let .word pub :: .word modifier :: .word fn :: .word name :: .group 40 params :: rest ← group [] [] tokens | none
  _root_.guard (pub == letters "export" && modifier == letters "async" && fn == letters "function" &&
    Effect.Reader.binding name && !Effect.specName name && !(letters "_rejects").isSuffixOf name &&
    !["Promise","Symbol","SuppressedError","DisposableStack","AsyncDisposableStack"].any (fun k => name == letters k))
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

end ECMA.DisposableStacks
