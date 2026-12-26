import BlockRead

/- Execution and the selected assertion use disjoint environments. In
   particular, mutating the formal parameters in a finally block cannot
   change the initial arguments seen by the assertion. -/
namespace ECMA.Blocks
open Primitive
open Effect (Store fromSnapshot)

def File.names (f : File) := f.params ++ f.body.targets

def File.output (f : File) (xs : List Int) := run f.names (fromSnapshot f.params xs) f.body

def Assertion.args (a : Assertion) (xs : List Int) (v : Int) :=
  fromSnapshot a.names (xs ++ [v])

def Assertion.Holds (a : Assertion) (xs : List Int) (v : Int) : Prop :=
  Effect.Evaluates a.names [] (a.args xs v) a.test.expr (.ok (.bool true))

inductive Verdict where
  | checked (v : Bool)
  | failed (e : Error)
  | unexpected
  deriving DecidableEq, Repr

def Assertion.tested (a : Assertion) (xs : List Int) (v : Int) : Option Verdict := do
  match ← Effect.evaluate a.names [] (a.args xs v) a.test.expr with
  | .ok (.bool b) => some (.checked b)
  | .error e => some (.failed e)
  | _ => none

def File.Meets (f : File) (xs : List Int) : Exit → Prop
  | .returned n => f.post.Holds xs n
  | .raised n => ∃ a, f.onThrow = some a ∧ a.Holds xs n
  | _ => False

def File.tested (f : File) (xs : List Int) : Exit → Option Verdict
  | .returned v => f.post.tested xs v
  | .raised v => match f.onThrow with
    | some a => a.tested xs v
    | none => some .unexpected
  | _ => some .unexpected

structure Observation where
  exit : Exit
  verdict : Verdict
  deriving DecidableEq, Repr

def File.observe (f : File) (xs : List Int) : Option Observation := do
  let out ← f.output xs
  return ⟨out.exit, ← f.tested xs out.exit⟩

def File.judge (f : File) (xs : List Int) := (f.observe xs).map fun o => o.verdict == .checked true

def check (ts js : List Nat) (xs : List Int) : Option Bool := do
  let f ← readPair ts js
  _root_.guard (f.params.length == xs.length)
  f.judge xs

def runFile (reading : Option File) (name : Ident) (xs : List Int) : Option Outcome := do
  let f ← reading
  _root_.guard (name == f.name && f.params.length == xs.length)
  f.output xs

structure Execution (ts js : List Nat) (f : File) (xs : List Int) (out : Outcome) : Prop where
  arity : f.params.length = xs.length
  source : runFile (readTS ts) f.name xs = some out
  emitted : runFile (readJS js) f.name xs = some out
  steps : Exec f.names (fromSnapshot f.params xs) f.body out
  trace : out.store = Effect.replay (fromSnapshot f.params xs) out.writes
  frame : ∀ x, x ∉ f.body.targets → out.store x = fromSnapshot f.params xs x

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ xs, f.params.length = xs.length → ∃ out,
    Execution ts js f xs out ∧ f.Meets xs out.exit

variable {ts js : List Nat} {f : File} {xs : List Int} {out other : Outcome}

theorem Assertion.accepted (a : Assertion) (v : Int) :
    a.tested xs v = some (.checked true) ↔ a.Holds xs v := by
  unfold tested
  constructor
  · intro h
    obtain ⟨c,read,ok⟩ := Option.bind_eq_some_iff.mp h
    cases c with
    | error => cases ok
    | ok value => cases value <;> cases ok; exact Effect.evaluate_sound read
  · intro h
    rw [show Effect.evaluate _ _ _ _ = some _ from Effect.Continuation.complete h]
    rfl

theorem File.accepted (f : File) (e : Exit) :
    f.tested xs e = some (.checked true) ↔ f.Meets xs e := by
  cases e with
  | normal | fault => simp [tested,Meets]
  | returned n => exact Assertion.accepted _ _
  | raised n =>
    cases o : f.onThrow with
    | none => simp [tested,Meets,o]
    | some a => simp [tested,Meets,o,Assertion.accepted]

theorem Corresponds.runs (pair : Corresponds ts js f) (name : Ident) (args : List Int) :
    runFile (readTS ts) name args = runFile (readJS js) name args := by
  rw [pair.1,pair.2]

theorem Corresponds.execution (pair : Corresponds ts js f) (arity : f.params.length = xs.length) :
    f.output xs = some out ↔ Execution ts js f xs out := by
  constructor
  · intro h
    have steps : Exec f.names (fromSnapshot f.params xs) f.body out := sound h
    exact ⟨arity,by simp [runFile,pair.1,arity,h,_root_.guard],
      by simp [runFile,pair.2,arity,h,_root_.guard],steps,steps.replay,steps.frame⟩
  · exact fun h => h.steps.complete

theorem Execution.unique (a : Execution ts js f xs out) (b : Execution ts js f xs other) :
    out = other := a.steps.deterministic b.steps

theorem Corresponds.judged (pair : Corresponds ts js f) (arity : f.params.length = xs.length) :
    f.judge xs = some true ↔ ∃ o, Execution ts js f xs o ∧ f.Meets xs o.exit := by
  constructor
  · intro h
    obtain ⟨obs,read,ok⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨out,ran,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨test,result,same⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj same
    obtain rfl : test = .checked true := beq_iff_eq.mp ok
    exact ⟨out,(pair.execution arity).mp ran,(f.accepted out.exit).mp result⟩
  · rintro ⟨out,ran,ok⟩
    have result := (f.accepted out.exit).mpr ok
    simp [File.judge, File.observe, (pair.execution arity).mpr ran, result]

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ xs, f.params.length = xs.length → f.judge xs = some true := by
  constructor
  · rintro ⟨g,other,all⟩
    obtain rfl := Option.some.inj (pair.1.symm.trans other.1)
    exact fun xs arity => (pair.judged arity).mpr (all xs arity)
  · exact fun ok => ⟨f,pair,fun xs arity => (pair.judged arity).mp (ok xs arity)⟩

theorem verify (parsed : readPair ts js = some f)
    (proof : Effect.All f.params.length fun args => f.judge args = some true) :
    ProgramCorrect ts js :=
  (readPair_iff.mp parsed).correct.mpr fun args arity => Effect.all_inputs _ _ proof args arity.symm

theorem failed_at (xs : List Int) (failed : check ts js xs = some false) :
    ¬ ProgramCorrect ts js := by
  intro ok
  obtain ⟨file,parsed,rest⟩ := Option.bind_eq_some_iff.mp failed
  have yes := (readPair_iff.mp parsed).correct.mp ok
  by_cases len : file.params.length = xs.length
  · simp [len, _root_.guard, yes xs len] at rest
  · simp [len, _root_.guard, failure] at rest

def Failure (ts js : List Nat) (f : File) (xs : List Int) (o : Observation) : Prop :=
  Corresponds ts js f ∧ ∃ out, Execution ts js f xs out ∧ out.exit = o.exit ∧
    f.tested xs out.exit = some o.verdict ∧ ¬ f.Meets xs out.exit

theorem Corresponds.failure (pair : Corresponds ts js f)
    (failed : check ts js xs = some false) (shown : f.observe xs = some o) :
    Failure ts js f xs o := by
  have arity : f.params.length = xs.length := by
    by_cases arity : f.params.length = xs.length
    · exact arity
    · simp [check, readPair_iff.mpr pair, arity, _root_.guard, Alternative.failure] at failed
  obtain ⟨out,ran,rest⟩ := Option.bind_eq_some_iff.mp shown
  obtain ⟨test,result,same⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj same
  refine ⟨pair,out,(pair.execution arity).mp ran,rfl,result,?_⟩
  intro ok
  have yes := (pair.judged arity).mpr ⟨out,(pair.execution arity).mp ran,ok⟩
  simp [check,readPair_iff.mpr pair, arity, _root_.guard, yes] at failed

end ECMA.Blocks
