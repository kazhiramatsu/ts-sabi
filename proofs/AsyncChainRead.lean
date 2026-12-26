import AsyncChainLaws

/- The two concrete texts are decoded independently. Exactly one exported
   async function returns a native chain, optionally inside try with
   catch or finally. Arrow, recovery and cleanup blocks use closed bigint
   arithmetic. The private postcondition must hold on every input, and
   every call must fulfill. A rejection is a failed contract. -/
namespace ECMA.AsyncChains
open Objects Promises PromiseChains Source
open AsyncFunctions (Condition)

structure File where
  name : Ident
  param : Ident
  first : Seed
  links : List PromiseChains.Stage
  control : Control
  postInput : Ident
  postResult : Ident
  post : Condition
  deriving DecidableEq

namespace Reader

private def returned (typed : Bool) (fuel : Nat) (outer : Ident) (items : List Item) :
    Option (Bool × Seed × List PromiseChains.Stage) := do
  let .word kw :: rest := items | none
  _root_.guard (kw == letters "return")
  if rest.head?.any (Item.named "await") then
    return (true, ← PromiseChains.Reader.chainBody typed fuel outer (.word kw :: rest.tail))
  return (false, ← PromiseChains.Reader.chainBody typed fuel outer items)

private def body (typed : Bool) (fuel : Nat) (outer : Ident) (items : List Item) :
    Option (Seed × List PromiseChains.Stage × Control) := do
  if items.head?.any (Item.named "try") then
    let _ :: .group 123 main :: rest := items | none
    let (waited,first,links) ← returned typed fuel outer main
    let (caught,rest) ← if rest.head?.any (Item.named "catch") then do
        let _ :: .group 123 handler :: tail := rest | none
        some (some (← PromiseChains.Reader.block typed fuel [outer] handler),tail)
      else some (none,rest)
    let cleanup ← match rest with
      | [] => some none
      | [.word fin,.group 123 raw] => do
        _root_.guard (fin == letters "finally")
        if raw.isEmpty then some (some Cleanup.empty)
        else some (some (.body (← PromiseChains.Reader.block typed fuel [outer] raw)))
      | _ => none
    _root_.guard (caught.isSome || cleanup.isSome)
    return (first,links,⟨waited,caught,cleanup⟩)
  let (waited,first,links) ← returned typed fuel outer items
  return (first,links,⟨waited,none,none⟩)

private def decode (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![34,35,39,47,92,96].contains c)
  _root_.guard (AsyncFunctions.Reader.contiguous text &&
    (text.splitOnP lineEnd).all PromiseChains.Reader.safeLine)
  let tokens ← lex text
  _root_.guard (tokens.all AsyncFunctions.Reader.clean)
  let .word pub :: .word modifier :: .word fn :: .word name :: .group 40 params :: rest ←
    group [] [] tokens | none
  _root_.guard (pub == letters "export" && modifier == letters "async" &&
    fn == letters "function" && Effect.Reader.binding name && !Effect.specName name &&
    name != letters "Promise")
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
  let post ← AsyncFunctions.Reader.condition [postInput,postResult] e
  let (first,links,control) ← body typed text.length param main
  return ⟨name,param,first,links,control,postInput,postResult,post⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let f ← decode typed text
  if f.control.permits f.links = true ∧ f.post.names ⊆ [f.postInput,f.postResult] then some f else none

theorem closed {text : List Nat} {typed : Bool} {f : File} (h : read typed text = some f) :
    f.control.permits f.links = true ∧ f.post.names ⊆ [f.postInput,f.postResult] := by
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

def File.locals (f : File) (x : Int) := Effect.put (fun _ => 0) f.param x
def File.args (f : File) (x y : Int) :=
  Effect.put (Effect.put (fun _ => 0) f.postInput x) f.postResult y

def File.output (f : File) (x : Int) :=
  f.control.eval (f.locals x) (Sequence.eval (f.locals x) (f.first.eval (f.locals x)) f.links)

def File.judge (f : File) (x : Int) : Bool :=
  match f.output x with
  | .success y => f.post.eval (f.args x y)
  | .failure _ => false

def check (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.judge x

def runFile (reading : Option File) (name : Ident) (x : Int) : Option Report := do
  let f ← reading
  _root_.guard (name == f.name)
  run (f.locals x) (f.first.eval (f.locals x)) f.links f.control

def File.Meets (f : File) (x y : Int) : Prop :=
  Effect.Evaluates [f.postInput,f.postResult] [] (f.args x y) f.post.expr (.ok (.bool true))

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x : Int, ∃ (r : Report) (y : Int),
    runFile (readTS ts) f.name x = some r ∧ runFile (readJS js) f.name x = some r ∧
    Completed (.success y) (steps (f.locals x) f.links f.control) r ∧ f.Meets x y

variable {ts js : List Nat} {f : File}

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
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

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (x : Int) :
    runFile (readTS ts) name x = runFile (readJS js) name x := by rw [pair.1,pair.2]

theorem Corresponds.total (pair : Corresponds ts js f) (x : Int) :
    ∃ r, runFile (readTS ts) f.name x = some r ∧ runFile (readJS js) f.name x = some r ∧
      Completed (f.output x) (steps (f.locals x) f.links f.control) r := by
  obtain ⟨r,ran,ok⟩ := AsyncChains.total (f.locals x) (f.first.eval (f.locals x))
    (Reader.closed pair.1).1
  exact ⟨r,by simp [runFile,pair.1,_root_.guard,ran],by simp [runFile,pair.2,_root_.guard,ran],ok⟩

theorem Corresponds.post_iff (pair : Corresponds ts js f) (x y : Int) :
    f.Meets x y ↔ f.post.eval (f.args x y) = true := by
  have actual := Effect.evaluate_sound (f.post.agrees (f.args x y) (Reader.closed pair.1).2)
  constructor
  · intro proof
    simpa using Effect.Evaluates.unique actual proof
  · intro ok
    rw [ok] at actual
    exact actual

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ x : Int, f.judge x = true := by
  constructor
  · rintro ⟨other,also,verified⟩ x
    obtain rfl : other = f := Option.some.inj (also.1.symm.trans pair.1)
    obtain ⟨t,y,ran,_,proved,post⟩ := verified x
    obtain ⟨u,actual,_,observed⟩ := pair.total x
    obtain rfl : t = u := Option.some.inj (ran.symm.trans actual)
    have result := proved.status.symm.trans observed.status
    have returned : other.output x = .success y := by
      cases value : other.output x <;>
        simp [value,PromiseChains.Result.outcome,Status.settled,Val.big] at result
      exact congrArg PromiseChains.Result.success result.symm
    simp [File.judge,returned,(pair.post_iff x y).mp post]
  · intro verified
    refine ⟨f,pair,?_⟩
    intro x
    obtain ⟨t,source,target,result⟩ := pair.total x
    have ok := verified x
    cases value : f.output x with
    | failure => simp [File.judge,value] at ok
    | success y =>
      rw [value] at result
      exact ⟨t,y,source,target,result,(pair.post_iff x y).mpr
        (by simpa [File.judge,value] using ok)⟩

theorem verify (parsed : readPair ts js = some f) (verified : ∀ x : Int, f.judge x = true) :
    ProgramCorrect ts js :=
  (readPair_iff.mp parsed).correct.mpr verified

theorem program_iff : ProgramCorrect ts js ↔ ∀ x : Int, check ts js x = some true := by
  constructor
  · rintro ⟨file,pair,proof⟩ x
    simp [check,readPair_iff.mpr pair,pair.correct.mp ⟨file,pair,proof⟩ x]
  · intro accepted
    obtain ⟨file,parsed,_⟩ := Option.map_eq_some_iff.mp (accepted 0)
    apply verify parsed
    intro x
    simpa [check,parsed] using accepted x

theorem failed_at (x : Int) (failed : check ts js x = some false) : ¬ ProgramCorrect ts js := by
  intro valid
  rw [program_iff.mp valid x] at failed
  contradiction

end ECMA.AsyncChains
