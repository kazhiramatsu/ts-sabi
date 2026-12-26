import AsyncIterationRead

/- Contracts observe the final bigint and its completion kind. The
   execution witness additionally fixes receiver identities, lexical
   writes, pending statuses at each await, the dispatched jobs and the
   absence of queued work after settlement. -/
namespace ECMA.AsyncIteration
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
    Option Model.Report := do
  let f ← reading
  _root_.guard (f.name == name)
  (Model.execute f.program x turns).map Model.observe

def File.report (f : File) (x : Int) (r : Bool) (y : Int) : Model.Report :=
  ⟨some (Reply.mk r y).status,some (f.program.finalLog x),Model.events f.program x,
    f.program.turns,[]⟩

structure Execution (ts js : List Nat) (f : File) (x : Int) (r : Bool) (y : Int) : Prop where
  handled : f.program.handled
  calculations : f.program.Calculates
  initial : runFile (readJS js) f.name x 0 = some (Model.waitingNext f.program x)
  closing : ∀ e, f.program.pull = .item e →
    runFile (readJS js) f.name x 1 = some (Model.waitingClose f.program x)
  source : runFile (readTS ts) f.name x f.program.turns = some (f.report x r y)
  emitted : runFile (readJS js) f.name x f.program.turns = some (f.report x r y)
  runs : ∃ target t seen, Model.execute f.program x f.program.turns = some (target,t) ∧
    Model.observe (target,t) = f.report x r y ∧ seen.length = f.program.turns ∧
    Promises.QueueTrace Model.host (Model.initial f.program x).world seen t.world

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x : Int, ∃ r y, Execution ts js f x r y ∧ f.Asserts x y r true

variable {ts js : List Nat} {f : File} {x y z : Int} {r r' b c : Bool}

theorem Execution.unique (left : Execution ts js f x r y) (right : Execution ts js f x r' z) :
    r = r' ∧ y = z := by
  have same := congrArg Model.Report.status (Option.some.inj (left.emitted.symm.trans right.emitted))
  cases r <;> cases r' <;> simp [File.report,Reply.status,Val.big] at same ⊢ <;> assumption

theorem Execution.effects (execution : Execution ts js f x r y) :
    ∃ target t, Model.execute f.program x f.program.turns = some (target,t) ∧
      t.world.promises target = some (Reply.mk r y).status ∧
      t.world.jobs = [] ∧ Model.log t.world.heap = some (f.program.finalLog x) ∧
      (Model.observe (target,t)).events = Model.events f.program x := by
  obtain ⟨target,t,_,ran,done,_⟩ := execution.runs
  exact ⟨target,t,ran,congrArg Model.Report.status done,congrArg Model.Report.jobs done,
    congrArg Model.Report.log done,congrArg Model.Report.events done⟩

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
  obtain ⟨handled,valid,_⟩ := Reader.closed pair.1
  have ran := Model.total f.program x
  have eq : Model.expected f.program x = f.report x (f.rejected x) (f.output x) := rfl
  refine ⟨handled,Program.calculates valid,?_,?_,?_,?_,?_⟩
  · simpa [runFile,pair.2,_root_.guard] using Model.before_next f.program x
  · intro e item
    simpa [runFile,pair.2,_root_.guard] using Model.before_close f.program x e item
  · simpa [runFile,pair.1,_root_.guard,Model.completed,eq] using ran
  · simpa [runFile,pair.2,_root_.guard,Model.completed,eq] using ran
  · rw [← eq]
    exact Model.execution f.program x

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

end ECMA.AsyncIteration
