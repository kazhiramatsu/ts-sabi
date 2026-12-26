import GeneratorYieldHistory
import AsyncRead

/- An exported synchronous generator and a private function named
   <generator>_yields(input, value). The assertion applies only to
   successful done=false replies. Each input must have at least one
   completed run containing a yield. Every finite request sequence,
   including abrupt and post-completion requests, must satisfy it. -/
namespace ECMA.Generators.Yields
open Objects Source

structure File where
  name : Ident
  param : Ident
  code : Code
  postInput : Ident
  postResult : Ident
  post : AsyncFunctions.Condition
  deriving DecidableEq

def File.generator (f : File) : Generators.File := ⟨f.name,f.param,f.code⟩

namespace Reader

-- Accepted texts cannot contain comments, strings, escapes or templates.
-- Keep the generator prefix byte for byte so the original reader checks
-- its own syntax, restricted line terminators and type annotations.
def splitMain (depth : Nat) (rev : List Nat) : List Nat → Option (List Nat × List Nat)
  | [] => none
  | 123 :: rest => splitMain (depth+1) (123 :: rev) rest
  | 125 :: rest =>
    if depth = 1 then some ((125 :: rev).reverse,rest)
    else if depth = 0 then none else splitMain (depth-1) (125 :: rev) rest
  | c :: rest => splitMain depth (c :: rev) rest

def decodeAs (mode : Generators.Reader.Mode) (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![34,35,39,47,92,96].contains c)
  let (main,claim) ← splitMain 0 [] text
  let generator ← Generators.Reader.readAs mode typed main
  _root_.guard (AsyncFunctions.Reader.contiguous claim &&
    (claim.splitOnP lineEnd).all AsyncFunctions.Reader.safeLine)
  let tokens ← lex claim
  _root_.guard (tokens.all AsyncFunctions.Reader.clean)
  let .word spec :: .word specName :: .group 40 args :: rest ← group [] [] tokens | none
  _root_.guard (spec == letters "function" && specName == generator.name ++ letters "_yields")
  let [x,y] := args.splitOnP (Item.atCode 44) | none
  let postInput ← AsyncFunctions.Reader.parameter typed x
  let postResult ← AsyncFunctions.Reader.parameter typed y
  _root_.guard (postInput != postResult)
  let [.group 123 (.word ret :: values)] ← AsyncFunctions.Reader.annotation typed false rest | none
  _root_.guard (ret == letters "return")
  let (e, [.punct 59]) ← Scalar.parse claim.length 1 values | none
  let post ← AsyncFunctions.Reader.condition [postInput,postResult] e
  return ⟨generator.name,generator.param,generator.code,postInput,postResult,post⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let f ← decodeAs .sync typed text
  if stable f.code = true ∧ f.post.names ⊆ [f.postInput,f.postResult] then some f else none

theorem closed {text : List Nat} {typed : Bool} {f : File} (h : read typed text = some f) :
    stable f.code = true ∧ f.post.names ⊆ [f.postInput,f.postResult] := by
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

def File.output (f : File) (x : Int) := (summary x f.code).values
def File.args (f : File) (x y : Int) :=
  Effect.put (Effect.put (fun _ => 0) f.postInput x) f.postResult y

def File.judge (f : File) (x : Int) : Bool :=
  !(f.output x).isEmpty && (f.output x).all (fun y => f.post.eval (f.args x y))

def check (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.judge x

def runFile (reading : Option File) (name : Ident) (x : Int) (h : Heap)
    (qs : List Request) : Option Batch :=
  Generators.runFile (reading.map File.generator) name x h qs

def File.Meets (f : File) (x y : Int) : Prop :=
  Effect.Evaluates [f.postInput,f.postResult] [] (f.args x y) f.post.expr (.ok (.bool true))

def File.Holds (f : File) (x : Int) (rs : List Reply) : Prop :=
  ∀ v ∈ observed rs, ∃ y, v = Val.big y ∧ f.Meets x y

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ (x : Int) (h : Heap),
    (∃ qs rs, runFile (readTS ts) f.name x h qs = some ⟨.completed,h,rs,[]⟩ ∧
      runFile (readJS js) f.name x h qs = some ⟨.completed,h,rs,[]⟩ ∧ observed rs ≠ []) ∧
    ∀ qs, ∃ t rs, runFile (readTS ts) f.name x h qs = some ⟨t,h,rs,[]⟩ ∧
      runFile (readJS js) f.name x h qs = some ⟨t,h,rs,[]⟩ ∧
      History h (f.generator.start x) qs rs t ∧ Idle t ∧ rs.length = qs.length ∧ f.Holds x rs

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

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (x : Int)
    (h : Heap) (qs : List Request) :
    runFile (readTS ts) name x h qs = runFile (readJS js) name x h qs := by rw [pair.1,pair.2]

theorem Corresponds.total (pair : Corresponds ts js f) (x : Int) (h : Heap) (qs : List Request) :
    ∃ t rs, runFile (readTS ts) f.name x h qs = some ⟨t,h,rs,[]⟩ ∧
      runFile (readJS js) f.name x h qs = some ⟨t,h,rs,[]⟩ ∧
      History h (f.generator.start x) qs rs t ∧ Idle t ∧ rs.length = qs.length ∧
      (observed rs).Sublist ((f.output x).map Val.big) := by
  have initial : Idle (f.generator.start x) := .start (f.code.pure x .undef)
  obtain ⟨rs,t,history,last⟩ := initial.total h qs
  have ran : runFile (some f) f.name x h qs = some ⟨t,h,rs,[]⟩ := by
    simpa [runFile,Generators.runFile,File.generator] using history.drive
  have exactPath := summarize (Reader.closed pair.1).1 x .undef
  exact ⟨t,rs,by rw [pair.1]; exact ran,by rw [pair.2]; exact ran,
    history,last,drive_length history.drive,exactPath.upper.history history⟩

theorem Corresponds.realized (pair : Corresponds ts js f) (x : Int) (h : Heap) :
    ∃ rs, runFile (readTS ts) f.name x h (canonical (f.output x)) = some ⟨.completed,h,rs,[]⟩ ∧
      runFile (readJS js) f.name x h (canonical (f.output x)) = some ⟨.completed,h,rs,[]⟩ ∧
      observed rs = (f.output x).map Val.big := by
  obtain ⟨e,_,ran⟩ := (summarize (Reader.closed pair.1).1 x .undef).canonical.realized h
  let rs := (f.output x).map reply ++ [e.reply]
  have result : runFile (some f) f.name x h (canonical (f.output x)) =
      some ⟨.completed,h,rs,[]⟩ := by
    simpa [runFile,Generators.runFile,File.generator,Generators.File.start,File.output,rs] using ran
  exact ⟨rs,by rw [pair.1]; exact result,by rw [pair.2]; exact result,observed_full _ _⟩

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
  · rintro ⟨other,matched,verified⟩ x
    have eq : other = f := Option.some.inj (matched.1.symm.trans pair.1)
    subst other
    let h : Heap := fun _ => {}
    obtain ⟨⟨qs,rs,ran,_,nonempty⟩,every⟩ := verified x h
    obtain ⟨_,_,also,_,_,_,_,sub⟩ := pair.total x h qs
    cases Option.some.inj (ran.symm.trans also)
    have emitted : f.output x ≠ [] := by
      intro none
      rw [none,List.map_nil] at sub
      exact nonempty (List.sublist_nil.mp sub)
    obtain ⟨full,left,_,all⟩ := pair.realized x h
    obtain ⟨_,_,same,_,_,_,_,holds⟩ := every (canonical (f.output x))
    cases Option.some.inj (left.symm.trans same)
    unfold File.Holds at holds
    rw [all] at holds
    simp only [File.judge,Bool.and_eq_true,List.all_eq_true]
    refine ⟨by simp [emitted],?_⟩
    intro y mem
    obtain ⟨n,eq,proof⟩ := holds (Val.big y) (List.mem_map.mpr ⟨y,mem,rfl⟩)
    cases eq
    exact (pair.post_iff x y).mp proof
  · intro verified
    refine ⟨f,pair,?_⟩
    intro x h
    have ok := verified x
    simp only [File.judge,Bool.and_eq_true,List.all_eq_true] at ok
    constructor
    · obtain ⟨rs,left,right,all⟩ := pair.realized x h
      refine ⟨_,rs,left,right,?_⟩
      rw [all]
      intro empty
      have none := List.map_eq_nil_iff.mp empty
      simp [none] at ok
    · intro qs
      obtain ⟨t,rs,left,right,history,idle,count,sub⟩ := pair.total x h qs
      refine ⟨t,rs,left,right,history,idle,count,?_⟩
      intro v hit
      obtain ⟨y,mem,rfl⟩ := List.mem_map.mp (sub.subset hit)
      exact ⟨y,rfl,(pair.post_iff x y).mpr (ok.2 y mem)⟩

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

end ECMA.Generators.Yields
