import PromiseAdoptionRead

/- Both source texts must dispatch the same jobs, reach the same status
   and satisfy the declared predicate. An unexpected rejection is fatal
   even if the reason equals the requested fulfillment value. -/
namespace ECMA.PromiseAdoption
open Objects
open Promises (Job Status)
open PromiseChains (promise)

def File.locals (f : File) (x : Int) := Effect.put (fun _ => 0) f.param x
def File.args (f : File) (x y : Int) :=
  Effect.put (Effect.put (fun _ => 0) f.postInput x) f.postResult y

def File.result (f : File) (x : Int) :=
  evaluate (f.locals x) (f.first.eval (f.locals x)) f.stages

def File.turns (f : File) (x : Int) :=
  count (f.locals x) (f.first.eval (f.locals x)) f.stages

def File.output (f : File) (x : Int) := (f.result x).argument

def File.rejected (f : File) (x : Int) :=
  match f.result x with
  | .success _ => false
  | .failure _ => true

def File.judge (f : File) (x : Int) :=
  (f.rejected x == f.expectsRejection) && f.post.eval (f.args x (f.output x))

def File.Asserts (f : File) (x y : Int) (rejection b : Bool) :=
  ∃ verdict, Effect.Evaluates [f.postInput,f.postResult] [] (f.args x y) f.post.expr
    (.ok (.bool verdict)) ∧ ((rejection == f.expectsRejection) && verdict) = b

def check (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.judge x
def terminal (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.output x
def rejected (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.rejected x

def runFile (reading : Option File) (name : Ident) (x : Int) : Option Report := do
  let f ← reading
  _root_.guard (f.name == name)
  run (f.locals x) (f.first.eval (f.locals x)) f.stages

def status (rejection : Bool) (y : Int) : Status :=
  if rejection then .rejected (.thrown (.big y)) else .fulfilled (.big y)

structure Execution (ts js : List Nat) (f : File) (x : Int) (rejection : Bool) (y : Int) : Prop where
  calculations : f.Calculates
  runs : ∃ s t, start (f.locals x) (f.first.eval (f.locals x)) f.stages = some s ∧
    runFile (readTS ts) f.name x = some t ∧ runFile (readJS js) f.name x = some t ∧
    t.last.promises (promise f.stages.length) = some (status rejection y) ∧
    t.last.jobs = [] ∧ t.seen.length = f.turns x ∧ History s t.seen t.last

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x : Int, ∃ r y, Execution ts js f x r y ∧ f.Asserts x y r true

variable {ts js : List Nat} {f : File} {x y z : Int} {r r' b c : Bool}

theorem Execution.unique (left : Execution ts js f x r y) (right : Execution ts js f x r' z) :
    r = r' ∧ y = z := by
  obtain ⟨s,t,_,_,ran,last,_⟩ := left.runs
  obtain ⟨u,v,_,_,again,done,_⟩ := right.runs
  cases Option.some.inj (ran.symm.trans again)
  have same := Option.some.inj (last.symm.trans done)
  cases r <;> cases r' <;> simp [status,Val.big] at same ⊢ <;> assumption

theorem Execution.fifo (execution : Execution ts js f x r y) :
    ∃ s t more, start (f.locals x) (f.first.eval (f.locals x)) f.stages = some s ∧
      runFile (readJS js) f.name x = some t ∧ t.seen = s.jobs ++ more ∧
      Promises.Retains s t.last ∧
      f.stages.length ≤ t.seen.length ∧ t.seen.length ≤ 4 * f.stages.length := by
  obtain ⟨s,t,init,_,ran,_,quiet,size,trace⟩ := execution.runs
  obtain ⟨more,fifo⟩ := trace.fifo
  refine ⟨s,t,more,init,ran,by simpa [quiet] using fifo,trace.retains,?_⟩
  rw [size]
  exact count_bounds _ _ _

theorem File.Asserts.unique (left : f.Asserts x y r b) (right : f.Asserts x y r c) :
    b = c := by
  obtain ⟨v,l,rfl⟩ := left
  obtain ⟨w,h,rfl⟩ := right
  cases Effect.Evaluates.unique l h
  rfl

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (x : Int) :
    runFile (readTS ts) name x = runFile (readJS js) name x := by rw [pair.1,pair.2]

theorem Corresponds.total (pair : Corresponds ts js f) (x : Int) :
    Execution ts js f x (f.rejected x) (f.output x) := by
  obtain ⟨s,t,init,done,size,trace,settled,quiet⟩ :=
    PromiseAdoption.total (f.locals x) (f.first.eval (f.locals x)) f.stages
  have actual : Status.settled (f.result x).outcome = status (f.rejected x) (f.output x) := by
    unfold File.rejected File.output
    cases f.result x <;> rfl
  refine ⟨File.calculates (Reader.closed pair.1).2.1,s,t,init,?_,?_,?_,quiet,size,trace⟩
  · simp [runFile,pair.1,_root_.guard,done]
  · simp [runFile,pair.2,_root_.guard,done]
  · rw [← actual]
    exact settled

theorem Corresponds.assertion (pair : Corresponds ts js f) (x : Int) :
    f.Asserts x (f.output x) (f.rejected x) (f.judge x) :=
  ⟨_,Effect.evaluate_sound (f.post.agrees _ (Reader.closed pair.1).2.2),rfl⟩

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ x : Int, f.judge x = true := by
  constructor
  · rintro ⟨other,matched,verified⟩ x
    have same := Option.some.inj (matched.1.symm.trans pair.1)
    subst other
    obtain ⟨_,_,both,post⟩ := verified x
    obtain ⟨rfl,rfl⟩ := both.unique (pair.total x)
    exact (pair.assertion x).unique post
  · intro valid
    refine ⟨f,pair,?_⟩
    intro x
    have actual := pair.assertion x
    rw [valid x] at actual
    exact ⟨_,_,pair.total x,actual⟩

theorem verify (parsed : readPair ts js = some f) (verified : ∀ x : Int, f.judge x = true) :
    ProgramCorrect ts js := (readPair_iff.mp parsed).correct.mpr verified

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

theorem counterexample (failed : check ts js x = some false) :
    ∃ f y, Corresponds ts js f ∧ Execution ts js f x (f.rejected x) y ∧ terminal ts js x = some y ∧
      f.Asserts x y (f.rejected x) false := by
  obtain ⟨file,parsed,bad⟩ := Option.map_eq_some_iff.mp failed
  have pair := readPair_iff.mp parsed
  have actual := pair.assertion x
  rw [bad] at actual
  exact ⟨file,_,pair,pair.total x,by simp [terminal,parsed],actual⟩

theorem wrong_result (failed : check ts js x = some false) (shown : terminal ts js x = some y) :
    ∃ f, Corresponds ts js f ∧ Execution ts js f x (f.rejected x) y ∧ f.Asserts x y (f.rejected x) false := by
  obtain ⟨file,z,pair,ran,reported,bad⟩ := counterexample failed
  cases Option.some.inj (reported.symm.trans shown)
  exact ⟨file,pair,ran,bad⟩

theorem wrong_status (failed : check ts js x = some false) (shown : terminal ts js x = some y)
    (exit : rejected ts js x = some r) :
    ∃ f, Corresponds ts js f ∧ Execution ts js f x r y ∧ f.Asserts x y r false := by
  obtain ⟨file,pair,ran,bad⟩ := wrong_result failed shown
  have actual : file.rejected x = r := by simpa [rejected,readPair_iff.mpr pair] using exit
  rw [← actual]
  exact ⟨file,pair,ran,bad⟩

end ECMA.PromiseAdoption
