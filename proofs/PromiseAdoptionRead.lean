import PromiseAdoptionRun

/- Strict paired reading for a native promise chain. We require at least
   one syntactically promise-returning handler. A nested .then is called
   on a fulfilled seed and a nested .catch on a rejected seed. No callback
   can mutate a captured local or access another global. The intrinsic
   Promise methods, constructor, species and job queue are pristine. -/
namespace ECMA.PromiseAdoption
open Source
open AsyncFunctions (Arithmetic Condition)
open PromiseChains (ActionCode Callback Seed)

structure File where
  name : Ident
  param : Ident
  first : Seed
  stages : List Stage
  expectsRejection : Bool
  postInput : Ident
  postResult : Ident
  post : Condition
  deriving DecidableEq

-- Check every lexical scope independently, including the arguments
-- of callbacks which are skipped on this particular execution.
inductive Expression where
  | value (scope : List Ident) (e : Arithmetic)
  | test (scope : List Ident) (e : Condition)

def Expression.valid : Expression → Bool
  | .value scope e => decide (e.names ⊆ scope)
  | .test scope e => decide (e.names ⊆ scope)

def Expression.Agrees (s : Effect.Store) : Expression → Prop
  | .value scope e => Effect.Evaluates scope [] s e.expr (.ok (.big (e.eval s)))
  | .test scope e => Effect.Evaluates scope [] s e.expr (.ok (.bool (e.eval s)))

def seedExpression (scope : List Ident) : Seed → Expression
  | .resolve e | .reject e => .value scope e

def expressions (scope : List Ident) : ActionCode → List Expression
  | .ret e | .raise e => [.value scope e]
  | .bind name e rest => .value scope e :: expressions (name :: scope) rest
  | .branch test yes no => .test scope test :: expressions scope yes ++ expressions scope no

def Handler.expressionsIn (outer : Ident) (h : Handler) : List Expression :=
  let scope := [h.param,outer]
  match h.code with
  | .plain body => expressions scope body
  | .adopted first inner =>
    seedExpression scope first :: inner.toList.flatMap fun f => expressions (f.param :: scope) f.code

def File.handlers (f : File) :=
  f.stages.flatMap fun stage => stage.ok.toList ++ stage.err.toList

def File.expressions (f : File) :=
  seedExpression [f.param] f.first :: f.handlers.flatMap (Handler.expressionsIn f.param)

def File.valid (f : File) : Bool := f.expressions.all Expression.valid
def File.Calculates (f : File) := ∀ e ∈ f.expressions, ∀ s, e.Agrees s

theorem File.calculates {f : File} (valid : f.valid) : f.Calculates := by
  intro e mem s
  have closed := List.all_eq_true.mp valid e mem
  cases e with
  | value _ e | test _ e =>
    exact Effect.evaluate_sound (e.agrees _ (of_decide_eq_true closed))

def Handler.returnsPromise (h : Handler) : Bool :=
  match h.code with
  | .plain _ => false
  | .adopted _ _ => true

namespace Reader

private def expr (fuel : Nat) (scope : List Ident) (raw : List Item) : Option Arithmetic := do
  let (e, []) ← Scalar.parse fuel 1 raw | none
  AsyncFunctions.Reader.arithmetic scope e

private def seed (typed : Bool) (fuel : Nat) (scope : List Ident) (raw : List Item) :
    Option (Seed × List Item) := do
  let .word name :: .punct 46 :: .word method :: rest := raw | none
  _root_.guard (name == letters "Promise")
  let rest ← match rest with
    | .punct 60 :: .word ty :: .punct 62 :: tail => do
      _root_.guard (typed && ty == letters "bigint")
      some tail
    | other => some other
  let .group 40 args :: tail := rest | none
  let e ← expr fuel scope args
  if method == letters "resolve" then return (.resolve e,tail)
  _root_.guard (method == letters "reject")
  return (.reject e,tail)

private def arrow (typed : Bool) (scope : List Ident) (raw : List Item) :
    Option (Ident × List Item) := do
  let (param,body) ← match raw with
    | .word x :: .arrow :: rest | .group 40 [.word x] :: .arrow :: rest => do
      _root_.guard (Effect.Reader.binding x)
      some (x,rest)
    | .group 40 [] :: .arrow :: rest => some ([],rest)
    | .group 40 params :: .arrow :: rest => do
      some (← AsyncFunctions.Reader.parameter typed params,rest)
    | _ => none
  _root_.guard (param != letters "Promise" && (param.isEmpty || !scope.contains param))
  return (param,body)

private def pureBody (typed : Bool) (fuel : Nat) (scope : List Ident) (body : List Item) :
    Option ActionCode :=
  match body with
  | [.group 123 stmts] => PromiseChains.Reader.block typed fuel scope stmts
  | _ => (expr fuel scope body).map .ret

private def returned (typed : Bool) (fuel : Nat) (scope : List Ident) (body : List Item) :
    Option Code := do
  let raw ← match body with
    | [.group 123 (.word ret :: rest)] => do
      _root_.guard (ret == letters "return" && rest.getLast?.any (Item.atCode 59))
      some rest.dropLast
    | _ => some body
  let (first,tail) ← seed typed fuel scope raw
  if tail.isEmpty then return .adopted first none
  let [.punct 46,.word method,.group 40 args] := tail | none
  _root_.guard (method == match first with
    | .resolve _ => letters "then"
    | .reject _ => letters "catch")
  let (param,code) ← arrow typed scope args
  return .adopted first (some ⟨param,← pureBody typed fuel (param :: scope) code⟩)

private def handler (typed : Bool) (fuel : Nat) (outer : Ident) (raw : List Item) :
    Option (Option Handler) := do
  if let [.word kw] := raw then
    _root_.guard (kw == letters "undefined")
    return none
  let (param,body) ← arrow typed [outer] raw
  let scope := [param,outer]
  let code ← returned typed fuel scope body <|> (pureBody typed fuel scope body).map Code.plain
  return some ⟨param,code⟩

private def stage (typed : Bool) (fuel : Nat) (outer method : Ident) (raw : List Item) :
    Option Stage := do
  let parse := handler typed fuel outer
  if method == letters "catch" then return ⟨true,none,← parse raw⟩
  _root_.guard (method == letters "then")
  if raw.isEmpty then return ⟨false,none,none⟩
  match raw.splitOnP (Item.atCode 44) with
  | [ok] => return ⟨false,← parse ok,none⟩
  | [ok,err] => return ⟨false,← parse ok,← parse err⟩
  | _ => none

private def stages (typed : Bool) (fuel : Nat) (outer : Ident) : List Item → Option (List Stage)
  | [.punct 59] => some []
  | .punct 46 :: .word method :: .group 40 args :: tail => do
    return (← stage typed fuel outer method args) :: (← stages typed fuel outer tail)
  | _ => none

private def decode (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![34,35,39,47,92,96].contains c)
  _root_.guard (AsyncFunctions.Reader.contiguous text &&
    (text.splitOnP lineEnd).all PromiseChains.Reader.safeLine)
  let tokens ← lex text
  _root_.guard (tokens.all AsyncFunctions.Reader.clean)
  let .word pub :: .word fn :: .word name :: .group 40 params :: rest ← group [] [] tokens | none
  _root_.guard (pub == letters "export" && fn == letters "function" &&
    Effect.Reader.binding name && !Effect.specName name && !(letters "_rejects").isSuffixOf name &&
    name != letters "Promise")
  let param ← AsyncFunctions.Reader.parameter typed params
  _root_.guard (param != letters "Promise")
  let .group 123 (.word start :: main) :: .word spec :: .word specName :: .group 40 args :: rest ←
    AsyncFunctions.Reader.annotation typed true rest | none
  _root_.guard (start == letters "return")
  let (first,tail) ← seed typed text.length [param] main
  let callbacks ← stages typed text.length param tail
  let rejecting := specName == name ++ letters "_rejects"
  _root_.guard (spec == letters "function" && (rejecting || specName == name ++ Effect.ensures))
  let [x,y] := args.splitOnP (Item.atCode 44) | none
  let input ← AsyncFunctions.Reader.parameter typed x
  let result ← AsyncFunctions.Reader.parameter typed y
  _root_.guard (input != result)
  let [.group 123 (.word ret :: values)] ← AsyncFunctions.Reader.annotation typed false rest | none
  _root_.guard (ret == letters "return")
  let (e, [.punct 59]) ← Scalar.parse text.length 1 values | none
  let post ← AsyncFunctions.Reader.condition [input,result] e
  return ⟨name,param,first,callbacks,rejecting,input,result,post⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let f ← decode typed text
  if f.handlers.any Handler.returnsPromise ∧ f.valid ∧ f.post.names ⊆ [f.postInput,f.postResult]
    then some f else none

theorem closed {typed : Bool} {text : List Nat} {f : File} (ok : read typed text = some f) :
    f.handlers.any Handler.returnsPromise ∧ f.valid ∧ f.post.names ⊆ [f.postInput,f.postResult] := by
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

end ECMA.PromiseAdoption
