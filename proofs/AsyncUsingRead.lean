import AsyncUsingExecution

/- One native async iterable yielding a resource. Both texts provide
   the disposal method, the binding hint, all four method writes, the
   body transfer, the close result, both catch arms and the postcondition.
   The body cannot continue or register additional resources. -/
namespace ECMA.AsyncUsing
open Source
open AsyncFunctions (Arithmetic Condition)
open AsyncIteration (localScope catchScope xName logName eName Closing)

structure File where
  name : Ident
  program : Program
  expectsRejection : Bool
  postInput : Ident
  postResult : Ident
  post : Condition
  deriving DecidableEq

def bothScope := [xName,logName,newest,older]

def Transfer.values : Transfer → List Arithmetic
  | .leave => []
  | .ret e | .raise e => [e]

def Program.values (p : Program) : List (List Ident × Arithmetic) :=
  [([xName],p.initial),(localScope,p.resource.write),(localScope,p.closing.expr),
   (localScope,p.acquireWrite),(localScope,p.nextWrite),(localScope,p.closeWrite),
   (localScope,p.bodyWrite),(bothScope,p.both.body),(catchScope,p.single.body),
   (localScope,p.fallback)] ++
    (p.transfer.values ++ p.resource.fault.toList).map fun e => (localScope,e)

def Program.valid (p : Program) := p.values.all fun (scope,e) => decide (e.names ⊆ scope)

def Program.Calculates (p : Program) :=
  ∀ scope e, (scope,e) ∈ p.values → ∀ s, Effect.Evaluates scope [] s e.expr (.ok (.big (e.eval s)))

theorem Program.calculates {p : Program} (valid : p.valid) : p.Calculates := by
  intro scope e mem s
  exact Effect.evaluate_sound (e.agrees s (of_decide_eq_true (List.all_eq_true.mp valid _ mem)))

namespace Reader
open AsyncIteration.Reader (statement assignment promise iterator source contiguous)

private def resource (fuel : Nat) (items : List Item) :
    Option (Bool × Resources.Code × List Item) := do
  let .word kw :: .word name :: .punct 61 :: .group 123 literal :: .punct 59 :: tail := items | none
  _root_.guard (kw == letters "const" && name == letters "resource")
  let async := literal.head?.any (Item.named "async")
  let rest := if async then literal.drop 1 else literal
  let [.group 91 [.word sym,.punct 46,.word key],.group 40 [],.group 123 body] := rest | none
  _root_.guard (sym == letters "Symbol" &&
    key == letters (if async then "asyncDispose" else "dispose"))
  let (write,rest) ← assignment fuel localScope body
  if rest.isEmpty then return (async,⟨write,none⟩,tail)
  let .word action :: value := rest | none
  _root_.guard (action == letters "throw")
  let (fault,[]) ← statement fuel localScope value | none
  return (async,⟨write,some fault⟩,tail)

private def item (typed : Bool) (items : List Item) : Option (List Item) := do
  let .word kw :: .word name :: .punct 61 :: .word ctor :: .punct 46 :: .word resolve ::
    .group 40 [.group 123 result] :: .punct 59 :: tail := items | none
  _root_.guard (kw == letters "const" && name == letters "item" &&
    ctor == letters "Promise" && resolve == letters "resolve")
  let .word done :: .punct 58 :: .word flag :: rest := result | none
  _root_.guard (done == letters "done" && flag == letters "false")
  let rest ← if typed then do
    let .word cast :: .word kind :: later := rest | none
    _root_.guard (cast == letters "as" && kind == letters "const")
    pure later
    else some rest
  let [.punct 44,.word value,.punct 58,.word ref] := rest | none
  _root_.guard (value == letters "value" && ref == letters "resource")
  return tail

private def loop (asyncMethod : Bool) (fuel : Nat) (items : List Item) :
    Option (Resources.Method × Arithmetic × Transfer) := do
  let [.word kw,.word aw,.group 40 header,.group 123 body] := items | none
  _root_.guard (kw == letters "for" && aw == letters "await")
  let awaited := header.head?.any (Item.named "await")
  let rest := if awaited then header.drop 1 else header
  let [.word decl,.word r,.word ofKw,.word src] := rest | none
  _root_.guard (decl == letters "using" && r == letters "r" && ofKw == letters "of" &&
    src == letters "source" && (!asyncMethod || awaited))
  let kind := if asyncMethod then Resources.Method.async else if awaited then .fallback else .sync
  let (write,.word exit :: rest) ← assignment fuel localScope body | none
  if exit == letters "break" then
    let [.punct 59] := rest | none
    return (kind,write,.leave)
  _root_.guard (exit == letters "return" || exit == letters "throw")
  let (value,[]) ← statement fuel localScope rest | none
  return (kind,write,if exit == letters "return" then .ret value else .raise value)

private def field (typed : Bool) (name : Ident) (property : String) (items : List Item) :
    Option (List Item) := do
  let .word kw :: .word id :: rest := items | none
  _root_.guard (kw == letters "const" && id == name)
  let rest ← if typed then do
    let .punct 58 :: .word ty :: tail := rest | none
    _root_.guard (ty == letters "bigint")
    pure tail
    else some rest
  let .punct 61 :: .word e :: .punct 46 :: .word key :: .punct 59 :: tail := rest | none
  _root_.guard (e == eName && key == letters property)
  return tail

private def action (fuel : Nat) (names : List Ident) (items : List Item) : Option Handler := do
  let .word kw :: rest := items | none
  _root_.guard (kw == letters "throw" || kw == letters "return")
  let (e,[]) ← statement fuel names rest | none
  return ⟨kw == letters "throw",e⟩

def handler (typed : Bool) (fuel : Nat) (items : List Item) :
    Option (Handler × Handler) := do
  let .word kw :: .group 40 [.word e,.word op,.word ctor] :: .group 123 both :: rest := items | none
  _root_.guard (kw == letters "if" && e == eName && op == letters "instanceof" &&
    ctor == letters "SuppressedError")
  let fields ← field typed older "suppressed" (← field typed newest "error" both)
  let [.word test,.group 40 [.word ty,.word err,.equal true true,.quoted big],
       .group 123 single,.word raise,.word other,.punct 59] := rest | none
  _root_.guard (test == letters "if" && ty == letters "typeof" && err == eName &&
    big == letters "bigint" && raise == letters "throw" && other == eName)
  return (← action fuel bothScope fields,← action fuel catchScope single)

private def program (typed : Bool) (fuel : Nat) (items : List Item) : Option Program := do
  let .word kw :: .word log :: .punct 61 :: rest := items | none
  _root_.guard (kw == letters "let" && log == logName)
  let (initial,rest) ← statement fuel [xName] rest
  let (asyncMethod,code,rest) ← resource fuel rest
  let (out,rest) ← promise typed fuel "closing" (← item typed rest)
  let closing ← match out with
    | .item _ => none
    | .done value => some (Closing.done value)
    | .reject reason => some (Closing.reject reason)
  let ty := if asyncMethod then "AsyncDisposable" else "Disposable"
  let (literal,rest) ← source typed rest ty
  let (acquire,next,close) ← iterator fuel literal
  let .word start :: .group 123 body :: .word caught :: .group 40 [.word error] ::
    .group 123 guardBody :: .word ret :: values := rest | none
  _root_.guard (start == letters "try" && caught == letters "catch" && error == eName &&
    ret == letters "return")
  let (kind,write,transfer) ← loop asyncMethod fuel body
  let (both,single) ← handler typed fuel guardBody
  let (fallback,[]) ← statement fuel localScope values | none
  return ⟨initial,kind,code,closing,acquire,next,close,write,transfer,both,single,fallback⟩

private def decode (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![35,39,47,92,96].contains c)
  _root_.guard (contiguous typed text && (text.splitOnP lineEnd).all AsyncFunctions.Reader.safeLine)
  let tokens ← lex text
  _root_.guard (tokens.all AsyncFunctions.Reader.clean)
  let .word pub :: .word modifier :: .word fn :: .word name :: .group 40 params :: rest ← group [] [] tokens | none
  _root_.guard (pub == letters "export" && modifier == letters "async" && fn == letters "function" &&
    Effect.Reader.binding name && !Effect.specName name && !(letters "_rejects").isSuffixOf name &&
    !["Promise","Symbol","SuppressedError"].any (fun k => name == letters k))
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

end ECMA.AsyncUsing
