import PromiseFinally
import AsyncRead

/- A single exported function returning a native promise chain, followed
   by its private bigint postcondition. Both texts must provide the seed,
   ordered links, handlers and assertion. Arrow bodies return or throw
   bigint values and may close over the outer bigint argument. The
   zero-argument finally callback may also be an empty block. -/
namespace ECMA.PromiseChains
open Objects Source
open AsyncFunctions (Arithmetic Condition)

inductive Seed where
  | resolve (value : Arithmetic)
  | reject (reason : Arithmetic)
  deriving DecidableEq

def Seed.eval (s : Effect.Store) : Seed → Result
  | .resolve value => .success (value.eval s)
  | .reject reason => .failure (reason.eval s)

structure File where
  name : Ident
  param : Ident
  first : Seed
  links : List Stage
  postInput : Ident
  postResult : Ident
  post : Condition
  deriving DecidableEq

namespace Reader

-- Arrow parameters and the arrow token cannot be separated by a
-- line terminator. Comments and escaped spellings are excluded below.
def safeLine (line : List Nat) : Bool :=
  AsyncFunctions.Reader.safeLine line && ![61,62].isPrefixOf (line.dropWhile space)

private def expr (fuel : Nat) (names : List Ident) (raw : List Item) : Option Arithmetic := do
  let (e, []) ← Scalar.parse fuel 1 raw | none
  AsyncFunctions.Reader.arithmetic names e

def block (typed : Bool) : Nat → List Ident → List Item → Option ActionCode
  | 0, _, _ => none
  | fuel + 1, names, .word kw :: items => do
    if kw == letters "return" || kw == letters "throw" then
      let (e, [.punct 59]) ← Scalar.parse fuel 1 items | none
      let value ← AsyncFunctions.Reader.arithmetic names e
      return if kw == letters "return" then .ret value else .raise value
    if kw == letters "const" then
      let .word name :: rest := items | none
      _root_.guard (Effect.Reader.binding name && !names.contains name)
      let rest ← match rest with
        | .punct 61 :: tail => some tail
        | .punct 58 :: .word ty :: .punct 61 :: tail => do
          _root_.guard (typed && ty == letters "bigint")
          some tail
        | _ => none
      let (e, .punct 59 :: tail) ← Scalar.parse fuel 1 rest | none
      let value ← AsyncFunctions.Reader.arithmetic names e
      return .bind name value (← block typed fuel (name :: names) tail)
    _root_.guard (kw == letters "if")
    let .group 40 raw :: .group 123 yes :: tail := items | none
    let (e, []) ← Scalar.parse fuel 1 raw | none
    let test ← AsyncFunctions.Reader.condition names e
    let no := match tail with
      | [.word alt, .group 123 arm] => if alt == letters "else" then arm else tail
      | _ => tail
    return .branch test (← block typed fuel names yes) (← block typed fuel names no)
  | _, _, _ => none

-- Empty arrows ignore the argument. The empty name is unspellable.
private def handler (typed : Bool) (fuel : Nat) (outer : Ident) (raw : List Item) :
    Option (Option Callback) := do
  if let [.word kw] := raw then
    _root_.guard (kw == letters "undefined")
    return none
  let (param, body) ← match raw with
    | .word x :: .arrow :: body | .group 40 [.word x] :: .arrow :: body => do
      _root_.guard (Effect.Reader.binding x)
      some (x, body)
    | .group 40 [] :: .arrow :: body => some ([], body)
    | .group 40 params :: .arrow :: body => do
      some (← AsyncFunctions.Reader.parameter typed params, body)
    | _ => none
  let names := [param, outer]
  let code ← match body with
    | [.group 123 stmts] => block typed fuel names stmts
    | _ => (expr fuel names body).map .ret
  return some ⟨param, code⟩

private def link (typed : Bool) (fuel : Nat) (outer methodName : Ident) (raw : List Item) :
    Option Stage := do
  if methodName == letters "finally" then
    let .group 40 [] :: .arrow :: body := raw | none
    if let [.group 123 []] := body then return .cleanup .empty
    let code ← match body with
      | [.group 123 stmts] => block typed fuel [outer] stmts
      | _ => (expr fuel [outer] body).map .ret
    return .cleanup (.body code)
  if methodName == letters "catch" then
    let some f ← handler typed fuel outer raw | none
    return .action (.catchCall (some f))
  _root_.guard (methodName == letters "then")
  if raw.isEmpty then return .action (.thenCall none none)
  match raw.splitOnP (Item.atCode 44) with
  | [ok] => do
    let some f ← handler typed fuel outer ok | none
    return .action (.thenCall (some f) none)
  | [ok, err] => do
    let some g ← handler typed fuel outer err | none
    return .action (.thenCall (← handler typed fuel outer ok) (some g))
  | _ => none

private def links (typed : Bool) (fuel : Nat) (outer : Ident) : List Item → Option (List Stage)
  | [.punct 59] => some []
  | .punct 46 :: .word methodName :: .group 40 args :: tail => do
    return (← link typed fuel outer methodName args) :: (← links typed fuel outer tail)
  | _ => none

def chainBody (typed : Bool) (fuel : Nat) (outer : Ident) (raw : List Item) :
    Option (Seed × List Stage) := do
  let .word ret :: .word base :: .punct 46 :: .word action :: rest := raw | none
  _root_.guard (ret == letters "return" && base == letters "Promise")
  let rest ← match rest with
    | .punct 60 :: .word ty :: .punct 62 :: tail => do
      _root_.guard (typed && ty == letters "bigint")
      some tail
    | other => some other
  let .group 40 arg :: tail := rest | none
  let value ← expr fuel [outer] arg
  let first ← if action == letters "resolve" then some (Seed.resolve value) else do
    _root_.guard (action == letters "reject")
    some (Seed.reject value)
  return (first, ← links typed fuel outer tail)

private def decode (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![34,35,39,47,92,96].contains c)
  _root_.guard (AsyncFunctions.Reader.contiguous text && (text.splitOnP lineEnd).all safeLine)
  let tokens ← lex text
  _root_.guard (tokens.all AsyncFunctions.Reader.clean)
  let .word pub :: .word fn :: .word name :: .group 40 params :: rest ← group [] [] tokens | none
  _root_.guard (pub == letters "export" && fn == letters "function" &&
    Effect.Reader.binding name && !Effect.specName name && name != letters "Promise")
  let param ← AsyncFunctions.Reader.parameter typed params
  _root_.guard (param != letters "Promise")
  let .group 123 main :: .word spec :: .word specName :: .group 40 args :: rest ←
    AsyncFunctions.Reader.annotation typed true rest | none
  _root_.guard (spec == letters "function" && specName == name ++ Effect.ensures)
  let [x,y] := args.splitOnP (Item.atCode 44) | none
  let postInput ← AsyncFunctions.Reader.parameter typed x
  let postResult ← AsyncFunctions.Reader.parameter typed y
  _root_.guard (postInput != postResult)
  let [.group 123 (.word ret :: values)] ← AsyncFunctions.Reader.annotation typed false rest | none
  _root_.guard (ret == letters "return")
  let (e, [.punct 59]) ← Scalar.parse text.length 1 values | none
  let post ← AsyncFunctions.Reader.condition [postInput, postResult] e
  let (first, callbacks) ← chainBody typed text.length param main
  return ⟨name, param, first, callbacks, postInput, postResult, post⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let f ← decode typed text
  if f.post.names ⊆ [f.postInput, f.postResult] then some f else none

theorem closed {text : List Nat} {typed : Bool} {f : File} (h : read typed text = some f) :
    f.post.names ⊆ [f.postInput, f.postResult] := by
  obtain ⟨_, _, later⟩ := Option.bind_eq_some_iff.mp h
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

def File.locals (f : File) (x : Int) := Effect.put (fun _ => 0) f.param x
def File.args (f : File) (x y : Int) :=
  Effect.put (Effect.put (fun _ => 0) f.postInput x) f.postResult y
def File.target (f : File) := promise f.links.length
def File.output (f : File) (x : Int) :=
  Sequence.eval (f.locals x) (f.first.eval (f.locals x)) f.links

def File.judge (f : File) (x : Int) : Bool :=
  match f.output x with
  | .success y => f.post.eval (f.args x y)
  | .failure _ => false

def check (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.judge x

def runFile (reading : Option File) (name : Ident) (x : Int) : Option (Ref × World) := do
  let f ← reading
  _root_.guard (name == f.name)
  return (f.target, ← Sequence.run (f.locals x) (f.first.eval (f.locals x)) f.links)

def File.Meets (f : File) (x y : Int) : Prop :=
  Effect.Evaluates [f.postInput, f.postResult] [] (f.args x y) f.post.expr (.ok (.bool true))

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x : Int, ∃ (t : World) (y : Int),
    runFile (readTS ts) f.name x = some (f.target, t) ∧
    runFile (readJS js) f.name x = some (f.target, t) ∧
    t.promises f.target = some (.fulfilled (.big y)) ∧ t.jobs = [] ∧ f.Meets x y

variable {ts js : List Nat} {f : File}

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro accepted
    obtain ⟨a, source, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨b, target, rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · subst b
      cases rest
      exact ⟨source, target⟩
    · contradiction
  · intro pair
    simp [readPair, pair.1, pair.2]

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (x : Int) :
    runFile (readTS ts) name x = runFile (readJS js) name x := by rw [pair.1, pair.2]

theorem Corresponds.total (pair : Corresponds ts js f) (x : Int) :
    ∃ t, runFile (readTS ts) f.name x = some (f.target, t) ∧
      runFile (readJS js) f.name x = some (f.target, t) ∧
      t.promises f.target = some (.settled (f.output x).outcome) ∧ t.jobs = [] := by
  obtain ⟨t, ran, status, idle⟩ := Sequence.total (f.locals x) (f.first.eval (f.locals x)) f.links
  exact ⟨t, by simp [runFile, pair.1, _root_.guard, ran],
    by simp [runFile, pair.2, _root_.guard, ran], status, idle⟩

theorem Corresponds.post_iff (pair : Corresponds ts js f) (x y : Int) :
    f.Meets x y ↔ f.post.eval (f.args x y) = true := by
  have actual := Effect.evaluate_sound (f.post.agrees (f.args x y) (Reader.closed pair.1))
  constructor
  · intro proof
    simpa using Effect.Evaluates.unique actual proof
  · intro ok
    rw [ok] at actual
    exact actual

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ x : Int, f.judge x = true := by
  constructor
  · rintro ⟨other, also, verified⟩ x
    obtain rfl : other = f := Option.some.inj (also.1.symm.trans pair.1)
    obtain ⟨t, y, ran, _, status, _, post⟩ := verified x
    obtain ⟨u, actual, _, result, _⟩ := pair.total x
    obtain rfl : t = u := (Prod.mk.inj (Option.some.inj (ran.symm.trans actual))).2
    rw [status] at result
    have returned : other.output x = .success y := by
      cases h : other.output x <;>
        simp [h, Result.outcome, Promises.Status.settled, Val.big] at result
      exact congrArg Result.success result.symm
    simp [File.judge, returned, (pair.post_iff x y).mp post]
  · intro verified
    refine ⟨f, pair, ?_⟩
    intro x
    obtain ⟨t, source, target, result, done⟩ := pair.total x
    have ok := verified x
    cases value : f.output x with
    | failure => simp [File.judge, value] at ok
    | success y =>
      rw [value] at result
      exact ⟨t, y, source, target, result, done, (pair.post_iff x y).mpr
        (by simpa [File.judge, value] using ok)⟩

theorem verify (parsed : readPair ts js = some f) (verified : ∀ x : Int, f.judge x = true) :
    ProgramCorrect ts js :=
  (readPair_iff.mp parsed).correct.mpr verified

theorem program_iff : ProgramCorrect ts js ↔ ∀ x : Int, check ts js x = some true := by
  constructor
  · rintro ⟨file, pair, proof⟩ x
    simp [check, readPair_iff.mpr pair, pair.correct.mp ⟨file, pair, proof⟩ x]
  · intro accepted
    obtain ⟨file, parsed, _⟩ := Option.map_eq_some_iff.mp (accepted 0)
    apply verify parsed
    intro x
    simpa [check, parsed] using accepted x

theorem failed_at (x : Int) (failed : check ts js x = some false) : ¬ ProgramCorrect ts js := by
  intro valid
  rw [program_iff.mp valid x] at failed
  contradiction

end ECMA.PromiseChains
