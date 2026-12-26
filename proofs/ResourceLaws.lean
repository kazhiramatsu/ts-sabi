import ResourceRead

/- A source guarantee requires successful, drained executions of both
   texts and an actually true postcondition. An uncaught throw is an
   explicit failed obligation. A parse failure is never a JS rejection. -/
namespace ECMA.Resources
open Objects

def Code.Calculates (code : Code) (x log : Int) : Prop :=
  Effect.Evaluates [xName,logName] [] (locals x log) code.write.expr
      (.ok (.big (code.call x log).1)) ∧
  ∀ e, code.fault = some e → ∃ n,
    Effect.Evaluates [xName,logName] [] (locals x (code.call x log).1) e.expr (.ok (.big n)) ∧
    (code.call x log).2 = .error (.thrown (.big n))

def Program.Calculates (p : Program) (x : Int) : Prop :=
  (∀ e, p.bodyFault = some e → ∃ n,
    Effect.Evaluates [xName,logName] [] (locals x x) e.expr (.ok (.big n)) ∧
    p.body x = .error (.single (.thrown (.big n)))) ∧
  ∀ d ∈ p.decls, ∀ kind code, d.value = .object kind code → ∀ log, code.Calculates x log

theorem Program.calculates {p : Program} (valid : p.valid) (x : Int) : p.Calculates x := by
  constructor
  · intro e fault
    obtain ⟨n,ran,out⟩ := p.throw_agrees x valid fault
    exact ⟨n,Effect.evaluate_sound ran,out⟩
  · intro d mem kind code shape log
    have good : code.valid := by
      have ok := (List.all_eq_true.mp valid.1) d mem
      simpa [shape,Literal.valid] using ok
    refine ⟨Effect.evaluate_sound (code.write_agrees x log good),?_⟩
    intro e fault
    obtain ⟨n,ran,out⟩ := code.throw_agrees x log good fault
    exact ⟨n,Effect.evaluate_sound ran,out⟩

def File.args (f : File) (x y : Int) :=
  Effect.put (Effect.put (fun _ => 0) f.postInput x) f.postResult y

def File.output (f : File) (x : Int) := (f.program.observation x).answer

def File.judge (f : File) (x : Int) : Bool :=
  match f.output x with
  | .ok y => f.post.eval (f.args x y)
  | .error _ => false

def File.Asserts (f : File) (x y : Int) (b : Bool) :=
  Effect.Evaluates [f.postInput,f.postResult] [] (f.args x y) f.post.expr (.ok (.bool b))

def check (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.judge x
def settlement (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.output x
def terminal (ts js : List Nat) (x : Int) := (settlement ts js x).bind Except.toOption

def runFile (reading : Option File) (name : Ident) (x : Int) (host : Promises.Host) :
    Option Promises.State := do
  let f ← reading
  _root_.guard (f.name == name)
  f.program.execute x host

structure Execution (ts js : List Nat) (f : File) (x : Int) (answer : Answer) : Prop where
  calculations : f.program.Calculates x
  order : (f.program.cleanup x).events.filterMap Event.called =
    ((entries f.program.decls 0).filterMap Entry.reference).reverse
  failures : errors (f.program.cleanup x).out =
    ((f.program.cleanup x).events.filterMap Event.failure).reverse ++ errors (f.program.body x)
  runs : ∀ host : Promises.Host, ∃ t,
    runFile (readTS ts) f.name x host = some t ∧ runFile (readJS js) f.name x host = some t ∧
    t.promises 1 = some (.settled (outcome answer)) ∧ t.jobs = [] ∧
    t.heap = (f.program.observation x).heap ∧
    Promises.QueueTrace host {heap := (f.program.observation x).heap}
      (jobs (f.program.observation x).first (f.program.cleanup x).events) t

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x : Int, ∃ y, Execution ts js f x (.ok y) ∧ f.Asserts x y true

variable {ts js : List Nat} {f : File} {x y : Int} {a b : Answer}

theorem Execution.unique (left : Execution ts js f x a) (right : Execution ts js f x b) :
    a = b := by
  obtain ⟨t,_,ran,done,_⟩ := left.runs {}
  obtain ⟨u,_,again,settled,_⟩ := right.runs {}
  cases Option.some.inj (ran.symm.trans again)
  have same := Option.some.inj (done.symm.trans settled)
  cases a <;> cases b <;> simp [outcome,Promises.Status.settled,Val.big] at same ⊢ <;> assumption

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (x : Int)
    (host : Promises.Host) :
    runFile (readTS ts) name x host = runFile (readJS js) name x host := by rw [pair.1,pair.2]

theorem Corresponds.total (pair : Corresponds ts js f) (x : Int) :
    Execution ts js f x (f.output x) := by
  refine ⟨Program.calculates (Reader.closed pair.1).1 x,f.program.order x,f.program.failures x,?_⟩
  intro host
  obtain ⟨t,ran,rest⟩ := f.program.total x host
  refine ⟨t,?_,?_,rest⟩ <;> simp [runFile,pair.1,pair.2,_root_.guard,ran]

theorem Corresponds.assertion (pair : Corresponds ts js f) (done : f.output x = .ok y) :
    f.Asserts x y (f.judge x) := by
  rw [File.judge,done]
  exact Effect.evaluate_sound (f.post.agrees _ (Reader.closed pair.1).2)

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ x : Int, f.judge x = true := by
  constructor
  · rintro ⟨other,matched,verified⟩ x
    have same := Option.some.inj (matched.1.symm.trans pair.1)
    subst other
    obtain ⟨_,both,post⟩ := verified x
    have done := (pair.total x).unique both
    simpa using Effect.Evaluates.unique (pair.assertion done) post
  · intro valid
    refine ⟨f,pair,?_⟩
    intro x
    have ran := pair.total x
    cases done : f.output x with
    | error _ => specialize valid x; simp [File.judge,done] at valid
    | ok y =>
      have actual := pair.assertion done
      rw [valid x] at actual
      rw [done] at ran
      exact ⟨y,ran,actual⟩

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
    ∃ f, Corresponds ts js f ∧ Execution ts js f x (f.output x) ∧
      (match f.output x with
       | .ok y => terminal ts js x = some y ∧ f.Asserts x y false
       | .error e => settlement ts js x = some (.error e)) := by
  obtain ⟨file,parsed,bad⟩ := Option.map_eq_some_iff.mp failed
  have pair := readPair_iff.mp parsed
  refine ⟨file,pair,pair.total x,?_⟩
  cases done : file.output x with
  | error e => simp [settlement,parsed,done]
  | ok y =>
    have actual := pair.assertion done
    rw [bad] at actual
    exact ⟨by simp [terminal,settlement,parsed,done,Except.toOption],actual⟩

theorem wrong_result (failed : check ts js x = some false) (shown : terminal ts js x = some y) :
    ∃ f, Corresponds ts js f ∧ Execution ts js f x (.ok y) ∧ f.Asserts x y false := by
  obtain ⟨file,pair,ran,bad⟩ := counterexample failed
  cases done : file.output x with
  | error e => simp [terminal,settlement,readPair_iff.mpr pair,done,Except.toOption] at shown
  | ok z =>
    rw [done] at ran bad
    cases Option.some.inj (bad.1.symm.trans shown)
    exact ⟨file,pair,ran,bad.2⟩

theorem rejected_at {e : Abrupt} (shown : settlement ts js x = some (.error e)) :
    ¬ ProgramCorrect ts js ∧ ∃ f, Corresponds ts js f ∧ Execution ts js f x (.error e) := by
  obtain ⟨file,parsed,done⟩ := Option.map_eq_some_iff.mp shown
  have pair := readPair_iff.mp parsed
  have actual := pair.total x
  rw [done] at actual
  exact ⟨failed_at x (by simp [check,parsed,File.judge,done]),file,pair,actual⟩

end ECMA.Resources
