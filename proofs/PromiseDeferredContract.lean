import PromiseDeferredRead

/- A successful contract demands an actual settlement of the required
   kind, with the two snapshots, the winner, the rejection reason, or
   the two ordered values or rejection reasons. An exhausted queue with a still-pending result is
   observable and falsifies every such completion claim. -/
namespace ECMA.Promises.Deferred

def check (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.judge x
def terminal (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.output x
def required (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.required x

def runFile (reading : Option File) (name : Ident) (x : Int) (jobs : Nat) :
    Option Report := do
  let f ← reading
  _root_.guard (f.name == name)
  mixedCheckpoint f.method (f.early x) (f.late x) jobs

def File.jobs (f : File) (x : Int) := (history (f.commands x)).count

def ArithmeticChecks (s : Effect.Store) (e : AsyncFunctions.Arithmetic) :=
  Effect.Evaluates e.names [] s e.expr (.ok (.big (e.eval s)))

def Statement.Checks (s : Effect.Store) : Statement → Prop
  | .call r => ArithmeticChecks s r.payload.value
  | .branch c a b =>
    Effect.Evaluates c.names [] s c.expr (.ok (.bool (c.eval s))) ∧
      ArithmeticChecks s a.payload.value ∧ ArithmeticChecks s b.payload.value

def Contract.Checks (s : Effect.Store) : Contract → Prop
  | .snapshots a b => ArithmeticChecks s a.value ∧ ArithmeticChecks s b.value
  | .winner v | .rejection v => ArithmeticChecks s v
  | .aggregate a b | .values a b => ArithmeticChecks s a ∧ ArithmeticChecks s b

def File.Calculates (f : File) (x : Int) :=
  (∀ statement ∈ f.prior ++ f.statements, statement.Checks (environment f.param x)) ∧
  f.post.Checks (environment f.postParam x)

theorem File.calculates (f : File) (x : Int) : f.Calculates x := by
  have valid (s : Effect.Store) (e : AsyncFunctions.Arithmetic) : ArithmeticChecks s e :=
    Effect.evaluate_sound (e.agrees _ (fun _ h => h))
  constructor
  · intro statement _
    cases statement with
    | call r => exact r.payload.evaluates _
    | branch c a b => exact ⟨c.evaluates _,a.payload.evaluates _,b.payload.evaluates _⟩
  · cases f.post with
    | winner | rejection => exact valid _ _
    | snapshots _ _ | aggregate _ _ | values _ _ => exact ⟨valid _ _,valid _ _⟩

structure Witness (ts js : List Nat) (f : File) (x : Int) (answer : Answer) : Prop where
  calculations : f.Calculates x
  source : runFile (readTS ts) f.name x (f.jobs x) = some (answer,0,answer.length)
  emitted : runFile (readJS js) f.name x (f.jobs x) = some (answer,0,answer.length)
  checkpoints : ∀ n, runFile (readJS js) f.name x n = predicted f.method (history (f.commands x)) n
  runs : Execution f.method (f.commands x) answer
  mixed : MixedExecution f.method (f.early x) (f.late x) answer

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x : Int, Witness ts js f x (f.required x)

variable {ts js : List Nat} {f : File} {x : Int} {answer : Answer}

theorem Corresponds.execution (pair : Corresponds ts js f) (name : Ident) (x : Int) (n : Nat) :
    runFile (readTS ts) name x n = runFile (readJS js) name x n := by
  rw [pair.1,pair.2]

theorem Corresponds.witness (pair : Corresponds ts js f) (x : Int) :
    Witness ts js f x (f.output x) := by
  have invoke (n : Nat) :
      runFile (readJS js) f.name x n = mixedCheckpoint f.method (f.early x) (f.late x) n := by
    simp [runFile,pair.2,_root_.guard]
  have finished : runFile (readJS js) f.name x (f.jobs x) =
      some (f.output x,0,(f.output x).length) := (invoke _).trans (mixed_observation ..)
  exact ⟨f.calculates x,(pair.execution _ _ _).trans finished,finished,
    fun n => (invoke n).trans (mixed_checkpoints ..),total ..,mixed_total ..⟩

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ x, f.judge x = true := by
  constructor
  · rintro ⟨g,other,proof⟩ x
    obtain rfl : g = f := Option.some.inj (other.1.symm.trans pair.1)
    exact (g.judge_mixed x).mpr (proof x).mixed
  · intro proof
    refine ⟨f,pair,?_⟩
    intro x
    have eq := mixed_execution_iff.mp ((f.judge_mixed x).mp (proof x))
    rw [eq]
    exact pair.witness x

theorem verify (parsed : readPair ts js = some f) (verified : ∀ x : Int, f.judge x = true) :
    ProgramCorrect ts js := (readPair_iff.mp parsed).correct.mpr verified

theorem program_iff : ProgramCorrect ts js ↔ ∀ x : Int, check ts js x = some true := by
  constructor
  · rintro ⟨g,pair,proof⟩ x
    simp [check,readPair_iff.mpr pair,pair.correct.mp ⟨g,pair,proof⟩ x]
  · intro proof
    cases parsed : readPair ts js with
    | none => simpa [check,parsed] using proof 0
    | some f =>
      apply verify parsed
      intro x
      simpa [check,parsed] using proof x

theorem failed_at (x : Int) (failed : check ts js x = some false) : ¬ ProgramCorrect ts js := by
  intro proof
  rw [program_iff.mp proof x] at failed
  contradiction

theorem counterexample (failed : check ts js x = some false) :
    ∃ f, Corresponds ts js f ∧ Witness ts js f x (f.output x) ∧ f.output x ≠ f.required x := by
  cases parsed : readPair ts js with
  | none => simp [check,parsed] at failed
  | some f =>
    have pair := readPair_iff.mp parsed
    exact ⟨f,pair,pair.witness x,by simpa [check,parsed,File.judge] using failed⟩

theorem wrong_result (failed : check ts js x = some false)
    (shown : terminal ts js x = some answer) :
    ∃ f, Corresponds ts js f ∧ Witness ts js f x answer ∧ answer ≠ f.required x := by
  obtain ⟨g,pair,witness,bad⟩ := counterexample failed
  simp only [terminal,readPair_iff.mpr pair,Option.map_some,Option.some.injEq] at shown
  exact shown ▸ ⟨g,pair,witness,bad⟩

theorem pending_result (shown : terminal ts js x = some .pending) :
    check ts js x = some false ∧ ∃ f t, Corresponds ts js f ∧
      execute f.method (f.commands x) (f.jobs x) = some t ∧
      Combinators.Source.PendingForever arena t := by
  cases parsed : readPair ts js with
  | none => simp [terminal,parsed] at shown
  | some f =>
    have pair := readPair_iff.mp parsed
    have pending : f.output x = .pending := by simpa [terminal,parsed] using shown
    have run := (pair.witness x).runs
    rw [pending] at run
    refine ⟨by simp [check,parsed,f.pending_fails x run],?_⟩
    obtain ⟨s,t,registered,ran,_,_,_,_,forever⟩ := run
    rw [registration] at registered
    cases registered
    rw [History.session, (queued _).1] at ran
    exact ⟨f,t,pair,ran,forever rfl⟩

theorem mixed_pending_result (shown : terminal ts js x = some .pending) :
    check ts js x = some false ∧ ∃ f t, Corresponds ts js f ∧
      mixedExecute f.method (f.early x) (f.late x) (f.jobs x) = some t ∧
      Combinators.Source.PendingForever arena t := by
  obtain ⟨failed,g,_,pair,_⟩ := pending_result shown
  have pending : g.output x = .pending := by
    simpa [terminal,readPair_iff.mpr pair] using shown
  have run := (pair.witness x).mixed.run
  rw [pending] at run
  obtain ⟨s,t,registration,ran,_,_,_,_,forever⟩ := run
  rw [mixed_registration] at registration
  cases registration
  change mixedExecute _ _ _ (history (g.commands x)).world.jobs.length = _ at ran
  rw [(queued _).1] at ran
  exact ⟨failed,g,t,pair,ran,forever rfl⟩

end ECMA.Promises.Deferred
