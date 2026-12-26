import AsyncGeneratorYield
import GeneratorYieldRead

/- The async generator is read from each text, keeping explicit awaits.
   For all primitive calls the assertion must hold already at every
   completed response, including while other requests remain pending.
   Every schedule must drain. Each input has a completed run with at
   least one successful done=false response. -/
namespace ECMA.AsyncGenerators.Yields
open Objects Projection
open Generators.Yields (stable summary)

structure File where
  name : Ident
  param : Ident
  code : Generators.Code
  postInput : Ident
  postResult : Ident
  post : AsyncFunctions.Condition
  deriving DecidableEq

def File.generator (f : File) : Generators.File := ⟨f.name,f.param,f.code⟩

namespace Reader

def read (typed : Bool) (text : List Nat) : Option File := do
  let a ← Generators.Yields.Reader.decodeAs .async typed text
  let f : File := ⟨a.name,a.param,a.code,a.postInput,a.postResult,a.post⟩
  if stable (erase f.code) = true ∧ f.post.names ⊆ [f.postInput,f.postResult] then some f else none

theorem closed {text : List Nat} {typed : Bool} {f : File} (h : read typed text = some f) :
    stable (erase f.code) = true ∧ f.post.names ⊆ [f.postInput,f.postResult] := by
  obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at later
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

def File.output (f : File) (x : Int) := (summary x (erase f.code)).values
def File.args (f : File) (x y : Int) :=
  Effect.put (Effect.put (fun _ => 0) f.postInput x) f.postResult y

def File.judge (f : File) (x : Int) : Bool :=
  !(f.output x).isEmpty && (f.output x).all (fun y => f.post.eval (f.args x y))

def check (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.judge x

def runFile (reading : Option File) (name : Ident) (x : Int) (cmds : List Command) :
    Option AsyncGenerators.State :=
  AsyncGenerators.runFile (reading.map File.generator) name x cmds

def File.Meets (f : File) (x y : Int) : Prop :=
  Effect.Evaluates [f.postInput,f.postResult] [] (f.args x y) f.post.expr (.ok (.bool true))

def File.Holds (f : File) (x : Int) (t : AsyncGenerators.State) : Prop :=
  ∀ v ∈ values t, ∃ y, v = Val.big y ∧ f.Meets x y

structure Drained (ts js : List Nat) (f : File) (x : Int) (cmds : List Command)
    (t : AsyncGenerators.State) : Prop where
  execution : ∃ actual n,
    Closed.Schedule (start (lower x .undef f.code) 1) cmds actual n t ∧
    runFile (readTS ts) f.name x (actual ++ List.replicate n .job) = some t ∧
    runFile (readJS js) f.name x (actual ++ List.replicate n .job) = some t
  completed : Closed.Completed cmds t
  checked : Prefix (root f.code x) cmds t

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x : Int,
    (∃ cmds t, Closed.Basic cmds ∧ Drained ts js f x cmds t ∧
      t.phase = .completed ∧ values t ≠ []) ∧
    (∀ cmds t, Closed.Basic cmds → runFile (readTS ts) f.name x cmds = some t →
      runFile (readJS js) f.name x cmds = some t ∧ Prefix (root f.code x) cmds t ∧ f.Holds x t) ∧
    (∀ cmds, Closed.Basic cmds → ∃ t, Drained ts js f x cmds t ∧ f.Holds x t)

variable {ts js : List Nat} {f : File} {x : Int} {cmds : List Command} {t : AsyncGenerators.State}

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
    (cmds : List Command) :
    runFile (readTS ts) name x cmds = runFile (readJS js) name x cmds := by rw [pair.1,pair.2]

theorem Corresponds.prefixRun (pair : Corresponds ts js f) (basic : Closed.Basic cmds)
    (ran : runFile (readTS ts) f.name x cmds = some t) :
    runFile (readJS js) f.name x cmds = some t ∧ Prefix (root f.code x) cmds t := by
  refine ⟨by rw [← pair.run_eq]; exact ran,?_⟩
  rw [pair.1] at ran
  simp [runFile,AsyncGenerators.runFile,File.generator,_root_.guard] at ran
  exact run_prefix f.code x 1 basic ran

theorem Corresponds.total (pair : Corresponds ts js f) (x : Int) (basic : Closed.Basic cmds) :
    ∃ t, Drained ts js f x cmds t := by
  obtain ⟨actual,n,t,schedule,done⟩ := Closed.total (lower_closed x .undef f.code) 1 basic
  have ran : runFile (some f) f.name x (actual ++ List.replicate n .job) = some t := by
    simpa [runFile,AsyncGenerators.runFile,File.generator,_root_.guard,Val.undef] using schedule.whole
  exact ⟨t,⟨actual,n,schedule,by rw [pair.1]; exact ran,by rw [pair.2]; exact ran⟩,
    done,scheduled_prefix basic schedule⟩

theorem Corresponds.realized (pair : Corresponds ts js f) (x : Int) :
    ∃ t, Drained ts js f x (probes (f.output x)) t ∧
      t.phase = .completed ∧ values t = (f.output x).map Val.big := by
  obtain ⟨t,drained⟩ := pair.total x (probe_basic (f.output x))
  exact ⟨t,drained,canonical_result (Reader.closed pair.1).1
    drained.checked.projection drained.completed⟩

theorem Corresponds.post_iff (pair : Corresponds ts js f) (x y : Int) :
    f.Meets x y ↔ f.post.eval (f.args x y) = true := by
  have actual := Effect.evaluate_sound (f.post.agrees (f.args x y) (Reader.closed pair.1).2)
  constructor
  · intro proof
    simpa using Effect.Evaluates.unique actual proof
  · intro ok
    rw [ok] at actual
    exact actual

theorem Corresponds.holds (pair : Corresponds ts js f) (accepted : f.judge x = true)
    (checked : Prefix (root f.code x) cmds t) : f.Holds x t := by
  have sub := projected_values (Reader.closed pair.1).1 checked.projection
  simp only [File.judge,Bool.and_eq_true,List.all_eq_true] at accepted
  intro v hit
  obtain ⟨y,mem,rfl⟩ := List.mem_map.mp (sub.subset hit)
  exact ⟨y,rfl,(pair.post_iff x y).mpr (accepted.2 y mem)⟩

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ x : Int, f.judge x = true := by
  constructor
  · rintro ⟨other,matched,verified⟩ x
    have eq : other = f := Option.some.inj (matched.1.symm.trans pair.1)
    subst other
    obtain ⟨⟨_,_,_,done,_,nonempty⟩,_,every⟩ := verified x
    have emitted : f.output x ≠ [] := by
      have sub := projected_values (Reader.closed pair.1).1 done.checked.projection
      intro none
      unfold File.output at none
      rw [none,List.map_nil] at sub
      exact nonempty (List.sublist_nil.mp sub)
    obtain ⟨t,drained,holds⟩ := every _ (probe_basic (f.output x))
    have full := (canonical_result (Reader.closed pair.1).1
      drained.checked.projection drained.completed).2
    unfold File.Holds at holds
    rw [full] at holds
    simp only [File.judge,Bool.and_eq_true,List.all_eq_true]
    refine ⟨by simp [emitted],?_⟩
    intro y mem
    obtain ⟨n,eq,proof⟩ := holds (Val.big y) (List.mem_map.mpr ⟨y,mem,rfl⟩)
    cases eq
    exact (pair.post_iff x y).mp proof
  · intro verified
    refine ⟨f,pair,?_⟩
    intro x
    refine ⟨?_,?_,?_⟩
    · obtain ⟨t,drained,completed,full⟩ := pair.realized x
      refine ⟨_,t,probe_basic _,drained,completed,?_⟩
      rw [full]
      intro empty
      have none := List.map_eq_nil_iff.mp empty
      have ok := verified x
      simp [File.judge,none] at ok
    · intro schedule t basic ran
      obtain ⟨also,checked⟩ := pair.prefixRun basic ran
      exact ⟨also,checked,pair.holds (verified x) checked⟩
    · intro schedule basic
      obtain ⟨t,drained⟩ := pair.total x basic
      exact ⟨t,drained,pair.holds (verified x) drained.checked⟩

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

end ECMA.AsyncGenerators.Yields
