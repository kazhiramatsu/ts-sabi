import AsyncUsingRead

/- Contracts observe the final bigint and its completion kind. The
   execution witness additionally fixes receiver identities, lexical
   writes, pending statuses at each await, the dispatched jobs and the
   absence of queued work after settlement. -/
namespace ECMA.AsyncUsing
open AsyncIteration.Model (Report observe host log)
open Objects

def File.args (f : File) (x y : Int) :=
  Effect.put (Effect.put (fun _ => 0) f.postInput x) f.postResult y
def File.output (f : File) (x : Int) := (f.program.reply x).value
def File.rejected (f : File) (x : Int) := (f.program.reply x).rejected
def File.judge (f : File) (x : Int) :=
  (f.rejected x == f.expectsRejection) && f.post.eval (f.args x (f.output x))

def File.Asserts (f : File) (x y : Int) (rejection b : Bool) :=
  ∃ verdict, Effect.Evaluates [f.postInput,f.postResult] [] (f.args x y) f.post.expr
    (.ok (.bool verdict)) ∧ ((rejection == f.expectsRejection) && verdict) = b

def check (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.judge x
def terminal (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.output x
def rejected (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.rejected x

def runFile (reading : Option File) (name : Ident) (x : Int) (turns : Nat) :
    Option Report := do
  let f ← reading
  _root_.guard (f.name == name)
  (Model.execute f.program x turns).map AsyncIteration.Model.observe

def File.report (f : File) (x : Int) (r : Bool) (y : Int) : Report :=
  Model.finished f.program x ⟨r,y⟩

structure Execution (ts js : List Nat) (f : File) (x : Int) (r : Bool) (y : Int) : Prop where
  calculations : f.program.Calculates
  initial : runFile (readJS js) f.name x 0 = some (Model.nextState f.program x)
  disposal : f.program.kind ≠ .sync →
    runFile (readJS js) f.name x 1 = some (Model.disposeState f.program x)
  closing : runFile (readJS js) f.name x (f.program.turns - 1) = some (Model.closeState f.program x)
  source : runFile (readTS ts) f.name x f.program.turns = some (f.report x r y)
  emitted : runFile (readJS js) f.name x f.program.turns = some (f.report x r y)
  runs : ∃ target t seen, Model.execute f.program x f.program.turns = some (target,t) ∧
    AsyncIteration.Model.observe (target,t) = f.report x r y ∧ seen.length = f.program.turns ∧
    Promises.QueueTrace host (Model.initial f.program x).world seen t.world

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x : Int, ∃ r y, Execution ts js f x r y ∧ f.Asserts x y r true

variable {ts js : List Nat} {f : File} {x y z : Int} {r r' b c : Bool}

-- The operational heap still contains the materialized error after
-- iterator close and the catch arm. Closing cannot reverse or overwrite
-- its two fields, even if the close result is another rejection.
set_option maxRecDepth 21000 in
set_option maxHeartbeats 1100000 in
theorem Model.wrapper (p : Program) (x : Int) (a b : AsyncFunctions.Arithmetic)
    (fault : p.resource.fault = some a) (body : p.transfer = .raise b) :
    (Model.execute p x p.turns).map (fun (_,t) => t.world.heap 6) =
      some (Resources.suppressedObject Resources.objectPrototype
        (.big (a.eval (AsyncIteration.locals x (p.disposed x))))
        (.big (b.eval (AsyncIteration.locals x (p.visited x))))) := by
  rcases p with ⟨_,kind,⟨_,err⟩,close,_,_,_,_,action,⟨rethrow,_⟩,_,_⟩
  change err = _ at fault
  change action = _ at body
  subst err action
  cases kind <;> cases close <;> cases rethrow <;> rfl'

theorem Execution.wrapper (execution : Execution ts js f x r y) (a b : AsyncFunctions.Arithmetic)
    (fault : f.program.resource.fault = some a) (body : f.program.transfer = .raise b) :
    ∃ target t, Model.execute f.program x f.program.turns = some (target,t) ∧
      t.world.promises target = some (AsyncIteration.Reply.mk r y).status ∧
      t.world.heap 6 = Resources.suppressedObject Resources.objectPrototype
        (.big (a.eval (AsyncIteration.locals x (f.program.disposed x))))
        (.big (b.eval (AsyncIteration.locals x (f.program.visited x)))) := by
  obtain ⟨target,t,_,ran,done,_⟩ := execution.runs
  have object := Model.wrapper f.program x a b fault body
  rw [ran] at object
  exact ⟨target,t,ran,congrArg Report.status done,Option.some.inj object⟩

theorem Execution.unique (left : Execution ts js f x r y) (right : Execution ts js f x r' z) :
    r = r' ∧ y = z := by
  have same := congrArg Report.status (Option.some.inj (left.emitted.symm.trans right.emitted))
  cases r <;> cases r' <;> simp [File.report,Model.finished,AsyncIteration.Reply.status,Val.big] at same ⊢ <;> assumption

theorem Execution.effects (execution : Execution ts js f x r y) :
    ∃ target t, Model.execute f.program x f.program.turns = some (target,t) ∧
      t.world.promises target = some (AsyncIteration.Reply.mk r y).status ∧
      t.world.jobs = [] ∧ log t.world.heap = some (f.program.closed x) ∧
      (AsyncIteration.Model.observe (target,t)).events = Model.events f.program x := by
  obtain ⟨target,t,_,ran,done,_⟩ := execution.runs
  exact ⟨target,t,ran,congrArg Report.status done,congrArg Report.jobs done,
    congrArg Report.log done,congrArg Report.events done⟩

theorem File.Asserts.unique (left : f.Asserts x y r b) (right : f.Asserts x y r c) :
    b = c := by
  obtain ⟨v,l,rfl⟩ := left
  obtain ⟨w,h,rfl⟩ := right
  cases Effect.Evaluates.unique l h
  rfl

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (x : Int) (turns : Nat) :
    runFile (readTS ts) name x turns = runFile (readJS js) name x turns := by rw [pair.1,pair.2]

theorem Corresponds.total (pair : Corresponds ts js f) (x : Int) :
    Execution ts js f x (f.rejected x) (f.output x) := by
  obtain ⟨initial,disposal,closing,done⟩ := Model.ordered f.program x
  have eq : Model.finished f.program x (f.program.reply x) = f.report x (f.rejected x) (f.output x) :=
    rfl
  refine ⟨Program.calculates (Reader.closed pair.1).1,?_,?_,?_,?_,?_,?_⟩
  · simpa [runFile,pair.2,_root_.guard] using initial
  · intro async
    simpa [runFile,pair.2,_root_.guard] using disposal async
  · simpa [runFile,pair.2,_root_.guard] using closing
  · simpa [runFile,pair.1,_root_.guard,Model.completed,eq] using done
  · simpa [runFile,pair.2,_root_.guard,Model.completed,eq] using done
  · rw [← eq]
    exact Model.execution f.program x

theorem Corresponds.assertion (pair : Corresponds ts js f) (x : Int) :
    f.Asserts x (f.output x) (f.rejected x) (f.judge x) :=
  ⟨_,Effect.evaluate_sound (f.post.agrees _ (Reader.closed pair.1).2),rfl⟩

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

end ECMA.AsyncUsing
