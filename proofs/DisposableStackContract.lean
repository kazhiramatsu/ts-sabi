import DisposableStackRead

/- Contracts observe the final bigint and its completion kind. The
   execution witness additionally fixes receiver identities, lexical
   writes, pending statuses at each await, the dispatched jobs and the
   absence of queued work after settlement. -/
namespace ECMA.DisposableStacks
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

def File.Checkpoints (f : File) (x : Int) (run : Nat → Option Report) :=
  let p := f.program
  p.mode = .async →
    run 0 = some (Model.waiting (p.before x) Model.started 3 0 (.ok .undef)) ∧
    run 1 = some (Model.waiting (p.afterDefer x) (Model.deferred p x) 3 1 (.ok .undef)) ∧
    run 2 = some (Model.waiting (p.afterAdopt x) (Model.adopted p x) 4 3
      (Model.resumed (p.adoptFault x))) ∧
    run 3 = some (Model.waiting (p.afterUse x) (Model.released p x) 5 4
      (Model.resumed (p.useFault x))) ∧
    run 4 = some (Model.waiting (p.afterUse x) (Model.released p x) 5 2
      (Model.releasedOutcome p x)) ∧
    (p.ok → run 5 = some (Model.waiting (p.afterUse x) (Model.events p x) 6 5 (.ok .undef)))

structure Execution (ts js : List Nat) (f : File) (x : Int) (r : Bool) (y : Int) : Prop where
  calculations : f.program.Calculates
  ownership : Model.prepare f.program x = some (Model.prepared f.program x,Model.heap f.program x)
  moved : disposed (Model.prepared f.program x) f.program.mode 30 = .ok true ∧
    disposed (Model.prepared f.program x) f.program.mode 31 = .ok false
  first : beginDispose (Model.prepared f.program x) f.program.mode 31 =
    .ok (Model.marked f.program,Model.entries f.program x)
  reentry : beginDispose (Model.marked f.program) f.program.mode 31 = .ok (Model.marked f.program,[])
  pending : f.Checkpoints x (runFile (readJS js) f.name x)
  source : runFile (readTS ts) f.name x f.program.turns = some (f.report x r y)
  emitted : runFile (readJS js) f.name x f.program.turns = some (f.report x r y)
  runs : ∃ target t seen, Model.execute f.program x f.program.turns = some (target,t) ∧
    AsyncIteration.Model.observe (target,t) = f.report x r y ∧ seen.length = f.program.turns ∧
    Promises.QueueTrace host (Model.initial (Model.heap f.program x)).world seen t.world

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x : Int, ∃ r y, Execution ts js f x r y ∧ f.Asserts x y r true

variable {ts js : List Nat} {f : File} {x y z : Int} {r r' b c : Bool}

theorem Execution.unique (left : Execution ts js f x r y) (right : Execution ts js f x r' z) :
    r = r' ∧ y = z := by
  have same := congrArg Report.status (Option.some.inj (left.emitted.symm.trans right.emitted))
  cases r <;> cases r' <;> simp [File.report,Model.finished,AsyncIteration.Reply.status,Val.big] at same ⊢ <;> assumption

theorem Execution.effects (execution : Execution ts js f x r y) :
    ∃ target t, Model.execute f.program x f.program.turns = some (target,t) ∧
      t.world.promises target = some (AsyncIteration.Reply.mk r y).status ∧
      t.world.jobs = [] ∧ log t.world.heap = some (f.program.afterUse x) ∧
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
  have done := Model.total f.program x
  have eq : Model.finished f.program x (f.program.reply x) = f.report x (f.rejected x) (f.output x) :=
    rfl
  refine ⟨Program.calculates (Reader.closed pair.1).1,Model.setup _ _,Model.flags _ _,
    Model.ready _ _,(Model.recursive _).2,?_,?_,?_,?_⟩
  · intro async
    obtain ⟨first,second⟩ := Model.reentered f.program x async
    obtain ⟨fourth,fifth⟩ := Model.after_use f.program x async
    simp only [runFile,pair.2,Option.bind_eq_bind,Option.bind_some,beq_self_eq_true,
      _root_.guard,↓reduceIte]
    exact ⟨first,second,Model.after_adopt _ _ async,fourth,fifth,Model.repeated _ _ async⟩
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

end ECMA.DisposableStacks
