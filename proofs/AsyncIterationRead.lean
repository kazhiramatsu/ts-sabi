import AsyncIterationExecution

/- Strict TS and ESNext reading. Fixed lexical names for the literal and
   its four writes prevent aliasing and rebinding of iterator methods.
   All expression operands and branch conditions are read from each
   text, as are the selected methods, promise outcomes and assertion. -/
namespace ECMA.AsyncIteration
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

def localScope := [xName,logName]
def visitScope := [xName,logName,yName]
def catchScope := [xName,logName,eName]

def Pull.expr : Pull → Arithmetic
  | .item e | .done e | .reject e => e

def Closing.expr : Closing → Arithmetic
  | .done e | .reject e => e

def Transfer.values : Transfer → List Arithmetic
  | .leave => []
  | .ret e | .raise e => [e]
  | .branch _ y n => y.values ++ n.values

def Transfer.tests : Transfer → List Condition
  | .leave | .ret _ | .raise _ => []
  | .branch test y n => test :: y.tests ++ n.tests

def Program.values (p : Program) : List (List Ident × Arithmetic) :=
  [([xName],p.initial),(localScope,p.pull.expr),(localScope,p.closing.expr),
   (localScope,p.acquireWrite),(localScope,p.nextWrite),(localScope,p.closeWrite),
   (visitScope,p.bodyWrite),(catchScope,p.handler),(localScope,p.fallback)] ++
    p.transfer.values.map fun e => (visitScope,e)

def Program.valid (p : Program) :=
  (p.values.all fun (scope,e) => decide (e.names ⊆ scope)) &&
  (p.transfer.tests.all fun c => decide (c.names ⊆ visitScope))

def Program.Calculates (p : Program) :=
  (∀ scope e, (scope,e) ∈ p.values → ∀ s, Effect.Evaluates scope [] s e.expr
    (.ok (.big (e.eval s)))) ∧
  (∀ c ∈ p.transfer.tests, ∀ s, Effect.Evaluates visitScope [] s c.expr (.ok (.bool (c.eval s))))

theorem Program.calculates {p : Program} (valid : p.valid) : p.Calculates := by
  obtain ⟨values,tests⟩ := Bool.and_eq_true_iff.mp valid
  constructor
  · intro scope e mem s
    exact Effect.evaluate_sound (e.agrees s (of_decide_eq_true (List.all_eq_true.mp values _ mem)))
  · intro c mem s
    exact Effect.evaluate_sound (c.agrees s (of_decide_eq_true (List.all_eq_true.mp tests _ mem)))

namespace Reader

-- A separated > and = is permitted only before the source literal
-- in "const source: AsyncIterable<bigint> = { ... }". An object literal
-- cannot occur in the comparison grammar. Other operators retain the
-- shared scalar reader's adjacency requirement.
def contiguous (typed : Bool) : List Nat → Bool
  | [] => true
  | c :: cs =>
    let tail := cs.dropWhile space
    let separated := (c == 60 || c == 62) && cs.head?.any space && tail.head? == some 61
    (!separated || (typed && c == 62 && ((tail.drop 1).dropWhile space).head? == some 123)) &&
      contiguous typed cs

private def expression (fuel : Nat) (names : List Ident) (items : List Item) :
    Option Arithmetic := do
  let (e,[]) ← Scalar.parse fuel 1 items | none
  AsyncFunctions.Reader.arithmetic names e

def statement (fuel : Nat) (names : List Ident) (items : List Item) :
    Option (Arithmetic × List Item) := do
  let (e,.punct 59 :: tail) ← Scalar.parse fuel 1 items | none
  return (← AsyncFunctions.Reader.arithmetic names e,tail)

def assignment (fuel : Nat) (scope : List Ident) (items : List Item) :
    Option (Arithmetic × List Item) := do
  let .word name :: .punct 61 :: rest := items | none
  _root_.guard (name == logName)
  statement fuel scope rest

private def result (typed : Bool) (fuel : Nat) (items : List Item) :
    Option (Bool × Arithmetic) := do
  let [.group 123 (.word done :: .punct 58 :: .word flag :: rest)] := items | none
  _root_.guard (done == letters "done" && (flag == letters "true" || flag == letters "false"))
  let rest ← if typed then do
    let .word cast :: .word kind :: tail := rest | none
    _root_.guard (cast == letters "as" && kind == letters "const")
    pure tail
    else some rest
  let .punct 44 :: .word value :: .punct 58 :: body := rest | none
  _root_.guard (value == letters "value")
  return (flag == letters "true",← expression fuel localScope body)

def promise (typed : Bool) (fuel : Nat) (binding : String) (items : List Item) :
    Option (Pull × List Item) := do
  let .word kw :: .word name :: .punct 61 :: .word native :: .punct 46 :: .word method ::
    .group 40 args :: .punct 59 :: tail := items | none
  _root_.guard (kw == letters "const" && name == letters binding && native == letters "Promise")
  if method == letters "reject" then return (.reject (← expression fuel localScope args),tail)
  _root_.guard (method == letters "resolve")
  let (done,value) ← result typed fuel args
  return (if done then .done value else .item value,tail)

private def method (fuel : Nat) (binding : String) (items : List Item) : Option Arithmetic := do
  let (write,[.word ret,.word name,.punct 59]) ← assignment fuel localScope items | none
  _root_.guard (ret == letters "return" && name == letters binding)
  return write

def iterator (fuel : Nat) (items : List Item) : Option (Arithmetic × Arithmetic × Arithmetic) := do
  let [.group 91 [.word sym,.punct 46,.word key],.group 40 [],.group 123 body] := items | none
  _root_.guard (sym == letters "Symbol" && key == letters "asyncIterator")
  let (first,[.word ret,.group 123 methods,.punct 59]) ← assignment fuel localScope body | none
  _root_.guard (ret == letters "return")
  let [.word next,.group 40 [],.group 123 pull,.punct 44,
       .word last,.group 40 [],.group 123 closing] := methods | none
  _root_.guard (next == letters "next" && last == letters "return")
  return (first,← method fuel "item" pull,← method fuel "closing" closing)

def source (typed : Bool) (items : List Item) (element : String := "bigint") :
    Option (List Item × List Item) := do
  let .word kw :: .word name :: rest := items | none
  _root_.guard (kw == letters "const" && name == letters "source")
  let rest ← if typed then do
    let .punct 58 :: .word iterable :: .punct 60 :: .word value :: .punct 62 :: tail := rest | none
    _root_.guard (iterable == letters "AsyncIterable" && value == letters element)
    pure tail
    else some rest
  let .punct 61 :: .group 123 literal :: .punct 59 :: tail := rest | none
  return (literal,tail)

private def transfer : Nat → List Item → Option Transfer
  | 0,_ => none
  | fuel+1,.word kw :: rest => do
    if kw == letters "break" then
      let [.punct 59] := rest | none
      return .leave
    if kw == letters "return" || kw == letters "throw" then
      let (e,[]) ← statement fuel visitScope rest | none
      return if kw == letters "return" then .ret e else .raise e
    _root_.guard (kw == letters "if")
    let .group 40 args :: .group 123 yes :: tail := rest | none
    let (e,[]) ← Scalar.parse fuel 1 args | none
    let test ← AsyncFunctions.Reader.condition visitScope e
    let no := match tail with
      | [.word alt,.group 123 arm] => if alt == letters "else" then arm else tail
      | _ => tail
    return .branch test (← transfer fuel yes) (← transfer fuel no)
  | _,_ => none

private def loop (fuel : Nat) (items : List Item) : Option (Arithmetic × Transfer) := do
  let [.word kw,.word aw,.group 40 [.word decl,.word y,.word ofKw,.word src],.group 123 body] :=
    items | none
  _root_.guard (kw == letters "for" && aw == letters "await" && decl == letters "const" &&
    y == yName && ofKw == letters "of" && src == letters "source")
  let (write,rest) ← assignment fuel visitScope body
  return (write,← transfer fuel rest)

private def handler (fuel : Nat) (items : List Item) : Option (Bool × Arithmetic) := do
  let [.word kw,.group 40 [.word ty,.word e,.equal true true,.quoted big],
       .group 123 (.word action :: rest),.word raise,.word other,.punct 59] := items | none
  _root_.guard (kw == letters "if" && ty == letters "typeof" && e == eName &&
    big == letters "bigint" && raise == letters "throw" && other == eName &&
    (action == letters "throw" || action == letters "return"))
  let (value,[]) ← statement fuel catchScope rest | none
  return (action == letters "throw",value)

private def program (typed : Bool) (fuel : Nat) (items : List Item) : Option Program := do
  let .word kw :: .word log :: .punct 61 :: rest := items | none
  _root_.guard (kw == letters "let" && log == logName)
  let (initial,rest) ← statement fuel [xName] rest
  let (pull,rest) ← promise typed fuel "item" rest
  let (second,rest) ← promise typed fuel "closing" rest
  let closing ← match second with
    | .item _ => none
    | .done value => some (Closing.done value)
    | .reject reason => some (Closing.reject reason)
  let (literal,rest) ← source typed rest
  let (acquire,next,close) ← iterator fuel literal
  let .word start :: .group 123 body :: .word caught :: .group 40 [.word error] ::
    .group 123 guardBody :: .word ret :: values := rest | none
  _root_.guard (start == letters "try" && caught == letters "catch" && error == eName &&
    ret == letters "return")
  let (write,action) ← loop fuel body
  let (rethrow,expr) ← handler fuel guardBody
  let (fallback,[]) ← statement fuel localScope values | none
  return ⟨initial,pull,closing,acquire,next,close,write,action,rethrow,expr,fallback⟩

private def decode (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![35,39,47,92,96].contains c)
  _root_.guard (contiguous typed text && (text.splitOnP lineEnd).all AsyncFunctions.Reader.safeLine)
  let tokens ← lex text
  _root_.guard (tokens.all AsyncFunctions.Reader.clean)
  let .word pub :: .word modifier :: .word fn :: .word name :: .group 40 params :: rest ← group [] [] tokens | none
  _root_.guard (pub == letters "export" && modifier == letters "async" && fn == letters "function" &&
    Effect.Reader.binding name && !Effect.specName name && !(letters "_rejects").isSuffixOf name &&
    !["Promise","Symbol"].any (fun k => name == letters k))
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
  if f.program.handled ∧ f.program.valid ∧ f.post.names ⊆ [f.postInput,f.postResult] then some f else none

theorem closed {typed : Bool} {text : List Nat} {f : File} (ok : read typed text = some f) :
    f.program.handled ∧ f.program.valid ∧ f.post.names ⊆ [f.postInput,f.postResult] := by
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

end ECMA.AsyncIteration
