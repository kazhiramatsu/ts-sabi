import GeneratorReturnHistory
import GeneratorYieldRead

/- A public generator followed by a private three-argument assertion
   named <generator>_returns(input, sent, result). The assertion speaks
   about the body's return and the value supplied to its first yield.
   Both texts must independently pass the original generator reader. -/
namespace ECMA.Generators.Returns
open Objects Source

structure File where
  name : Ident
  param : Ident
  code : Code
  postInput : Ident
  postSent : Ident
  postResult : Ident
  post : AsyncFunctions.Condition
  deriving DecidableEq

def File.generator (f : File) : Generators.File := ⟨f.name,f.param,f.code⟩

def File.labels (f : File) := [f.postInput,f.postSent,f.postResult]

namespace Reader

private def decode (mode : Generators.Reader.Mode) (typed : Bool) (text : List Nat) :
    Option File := do
  _root_.guard (text.all fun c => c < 128 && ![34,35,39,47,92,96].contains c)
  let (main,claim) ← Yields.Reader.splitMain 0 [] text
  let generator ← Generators.Reader.readAs mode typed main
  _root_.guard (AsyncFunctions.Reader.contiguous claim &&
    (claim.splitOnP lineEnd).all AsyncFunctions.Reader.safeLine)
  let tokens ← lex claim
  _root_.guard (tokens.all AsyncFunctions.Reader.clean)
  let .word spec :: .word specName :: .group 40 args :: rest ← group [] [] tokens | none
  _root_.guard (spec == letters "function" && specName == generator.name ++ letters "_returns")
  let [x,s,y] := args.splitOnP (Item.atCode 44) | none
  let postInput ← AsyncFunctions.Reader.parameter typed x
  let postSent ← AsyncFunctions.Reader.parameter typed s
  let postResult ← AsyncFunctions.Reader.parameter typed y
  _root_.guard [postInput,postSent,postResult].Nodup
  let [.group 123 (.word ret :: values)] ← AsyncFunctions.Reader.annotation typed false rest | none
  _root_.guard (ret == letters "return")
  let (e, [.punct 59]) ← Scalar.parse claim.length 1 values | none
  let post ← AsyncFunctions.Reader.condition [postInput,postSent,postResult] e
  return ⟨generator.name,generator.param,generator.code,postInput,postSent,postResult,post⟩

def read (mode : Generators.Reader.Mode) (typed : Bool) (text : List Nat) : Option File := do
  let f ← decode mode typed text
  if accepts f.code = true ∧ f.post.names ⊆ f.labels then some f else none

theorem closed {text : List Nat} {typed : Bool} {f : File} {mode : Generators.Reader.Mode}
    (h : read mode typed text = some f) : accepts f.code = true ∧ f.post.names ⊆ f.labels := by
  obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp h
  split at later
  · cases later; assumption
  · contradiction

def pair (mode : Generators.Reader.Mode) (ts js : List Nat) : Option File := do
  let f ← read mode true ts
  let g ← read mode false js
  if f = g then some f else none

theorem pair_iff {mode : Generators.Reader.Mode} {ts js : List Nat} {f : File} :
    pair mode ts js = some f ↔ read mode true ts = some f ∧ read mode false js = some f := by
  constructor
  · intro accepted
    obtain ⟨a,source,rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨b,target,rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · subst b
      cases rest
      exact ⟨source,target⟩
    · contradiction
  · intro matched
    simp [pair,matched.1,matched.2]

end Reader

def File.args (f : File) (x sent y : Int) : Effect.Store :=
  Effect.put (Effect.put (Effect.put (fun _ => 0) f.postInput x) f.postSent sent) f.postResult y

def File.output (f : File) (x sent : Int) := summarize sent (f.code.body x .undef)

def File.tests (f : File) (x sent : Int) : Exit → Bool
  | .returned (.prim (.big y)) => f.post.eval (f.args x sent y)
  | _ => false

def File.judge (f : File) (x sent : Int) :=
  (f.output x sent).any fun t => f.tests x sent t.exit

def File.Meets (f : File) (x sent y : Int) : Prop :=
  Effect.Evaluates f.labels [] (f.args x sent y) f.post.expr (.ok (.bool true))

def File.Violated (f : File) (x sent : Int) : Exit → Prop
  | .returned (.prim (.big y)) =>
    Effect.Evaluates f.labels [] (f.args x sent y) f.post.expr (.ok (.bool false))
  | _ => True

theorem File.tests_iff {f : File} (closed : f.post.names ⊆ f.labels) (x sent : Int) (e : Exit) :
    f.tests x sent e = true ↔ ∃ y, e = .returned (.big y) ∧ f.Meets x sent y := by
  cases e with
  | normal | raised => simp [tests]
  | returned v =>
    cases v with
    | ref => simp [tests,Val.big]
    | prim p =>
      cases p <;> try simp [tests,Val.big]
      rename_i y
      have actual := Effect.evaluate_sound (f.post.agrees (f.args x sent y) closed)
      constructor
      · intro ok
        rw [ok] at actual
        exact actual
      · intro proof
        simpa using Effect.Evaluates.unique actual proof

theorem File.violated {f : File} {x sent : Int} {e : Exit} (closed : f.post.names ⊆ f.labels)
    (bad : f.tests x sent e = false) : f.Violated x sent e := by
  cases e with
  | normal | raised => trivial
  | returned v =>
    cases v with
    | ref => trivial
    | prim p =>
      cases p <;> try trivial
      rename_i y
      rw [tests] at bad
      have actual := Effect.evaluate_sound (f.post.agrees (f.args x sent y) closed)
      rw [bad] at actual
      exact actual

theorem File.judge_iff {f : File} {x sent : Int} {t : Trace}
    (closed : f.post.names ⊆ f.labels) (summary : Describes sent (f.code.body x .undef) t) :
    f.judge x sent = true ↔ ∃ y, t.exit = .returned (.big y) ∧ f.Meets x sent y := by
  simpa [judge,output,summary.found] using File.tests_iff closed x sent t.exit

theorem File.failed {f : File} {x sent : Int} {t : Trace}
    (closed : f.post.names ⊆ f.labels) (summary : Describes sent (f.code.body x .undef) t)
    (bad : f.judge x sent = false) : f.Violated x sent t.exit := by
  apply File.violated closed
  simpa [judge,output,summary.found] using bad

def readTS := Reader.read .sync true
def readJS := Reader.read .sync false
def readPair := Reader.pair .sync
def Corresponds (ts js : List Nat) (f : File) := readTS ts = some f ∧ readJS js = some f
def check (ts js : List Nat) (x sent : Int) := (readPair ts js).map fun f => f.judge x sent

def terminal (ts js : List Nat) (x sent : Int) : Option Reply := do
  let f ← readPair ts js
  return (← f.output x sent).exit.reply

def runFile (reading : Option File) (name : Ident) (x : Int) (h : Heap)
    (qs : List Generators.Request) := Generators.runFile (reading.map File.generator) name x h qs

theorem readPair_iff {ts js : List Nat} {f : File} :
    readPair ts js = some f ↔ Corresponds ts js f := Reader.pair_iff

end ECMA.Generators.Returns
