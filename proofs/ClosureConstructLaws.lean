import ClosureConstructRead

/- A successful proof identifies the final heap, result and complete
   effect trace of both texts, including any prototype getter calls. It
   also checks the arithmetic and the assertion in the expression model.
   The two arrow cases require the original TypeError before the catch. -/
namespace ECMA.Closures.Construct
open Objects

def Site.argument (x : Int) (fixed : AsyncFunctions.Arithmetic) : Site → Int
  | .ordinary arg | .alternate arg => arg.eval (Model.scope x)
  | .bound => fixed.eval (Model.scope x)

def Builder.selected (b : Builder) :=
  match b.site with
  | .alternate _ => b.alternate
  | _ => b.direct

def Program.Calculates (x : Int) : Program → Prop
  | .build b =>
    let n := b.site.argument x b.fixed
    Effect.Evaluates [Model.xName] [] (Model.scope x) b.fixed.expr
        (.ok (.big (b.fixed.eval (Model.scope x)))) ∧
      (match b.site with
       | .ordinary arg | .alternate arg =>
         Effect.Evaluates [Model.xName] [] (Model.scope x) arg.expr (.ok (.big n))
       | .bound => True) ∧
      Effect.Evaluates [Model.xName,Model.vName] [] (Model.frame x n)
        b.selected.expr (.ok (.big (Model.raw x b)))
  | .arrow =>
    Model.attempt x false (Model.arrowHeap x) =
      some ⟨Model.arrowHeap x,.error (.error .typeError),[]⟩
  | .arrowTarget =>
    Model.attempt x true (Model.arrowHeap x) =
      some ⟨Model.arrowHeap x,.error (.error .typeError),[]⟩

theorem Program.calculates {p : Program} (valid : p.valid) (x : Int) : p.Calculates x := by
  cases p with
  | arrow => exact Model.arrow_error x false
  | arrowTarget => exact Model.arrow_error x true
  | build b =>
    obtain ⟨own,other,fixed,site⟩ := b
    obtain ⟨direct,alternate,bound,argument⟩ := valid
    have boundOk := Effect.evaluate_sound (fixed.agrees (Model.scope x) bound)
    cases site with
    | ordinary arg =>
      exact ⟨boundOk,Effect.evaluate_sound (arg.agrees _ argument),
        Effect.evaluate_sound (own.agrees _ direct)⟩
    | bound => exact ⟨boundOk,trivial,Effect.evaluate_sound (own.agrees _ direct)⟩
    | alternate arg =>
      exact ⟨boundOk,Effect.evaluate_sound (arg.agrees _ argument),
        Effect.evaluate_sound (other.agrees _ alternate)⟩

def File.args (f : File) (x y : Int) :=
  Effect.put (Effect.put (fun _ => 0) f.postInput x) f.postResult y

def File.output (f : File) (x : Int) := f.program.answer x

def File.judge (f : File) (x : Int) := f.post.eval (f.args x (f.output x))

def File.Asserts (f : File) (x y : Int) (b : Bool) :=
  Effect.Evaluates [f.postInput,f.postResult] [] (f.args x y) f.post.expr (.ok (.bool b))

def check (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.judge x
def terminal (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.output x

def runFile (reading : Option File) (name : Ident) (x : Int) : Option (Finish Val) := do
  let f ← reading
  _root_.guard (f.name == name)
  f.program.run x

structure Execution (ts js : List Nat) (f : File) (x y : Int) : Prop where
  source : runFile (readTS ts) f.name x = some ⟨f.program.heap x,.ok (.big y),f.program.trace x⟩
  emitted : runFile (readJS js) f.name x = some ⟨f.program.heap x,.ok (.big y),f.program.trace x⟩
  calculations : f.program.Calculates x

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x : Int, ∃ y, Execution ts js f x y ∧ f.Asserts x y true

variable {ts js : List Nat} {f : File} {x y z : Int}

theorem Execution.unique (a : Execution ts js f x y) (b : Execution ts js f x z) : y = z := by
  cases Option.some.inj (a.emitted.symm.trans b.emitted)
  rfl

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (x : Int) :
    runFile (readTS ts) name x = runFile (readJS js) name x := by rw [pair.1,pair.2]

theorem Corresponds.total (pair : Corresponds ts js f) (x : Int) :
    Execution ts js f x (f.output x) := by
  refine ⟨?_,?_,Program.calculates (Reader.closed pair.1).1 x⟩
  · simp [runFile,pair.1,_root_.guard,Program.executed,File.output]
  · simp [runFile,pair.2,_root_.guard,Program.executed,File.output]

theorem Corresponds.assertion (pair : Corresponds ts js f) (x : Int) :
    f.Asserts x (f.output x) (f.judge x) :=
  Effect.evaluate_sound (f.post.agrees _ (Reader.closed pair.1).2)

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ x : Int, f.judge x = true := by
  constructor
  · rintro ⟨other,matched,verified⟩ x
    have same := Option.some.inj (matched.1.symm.trans pair.1)
    subst other
    obtain ⟨_,both,post⟩ := verified x
    rw [both.unique (pair.total x)] at post
    simpa using Effect.Evaluates.unique (pair.assertion x) post
  · intro valid
    refine ⟨f,pair,?_⟩
    intro x
    have actual := pair.assertion x
    rw [valid x] at actual
    exact ⟨_,pair.total x,actual⟩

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
    ∃ f y, Corresponds ts js f ∧ Execution ts js f x y ∧ terminal ts js x = some y ∧
      f.Asserts x y false := by
  obtain ⟨file,parsed,bad⟩ := Option.map_eq_some_iff.mp failed
  have pair := readPair_iff.mp parsed
  have actual := pair.assertion x
  rw [bad] at actual
  exact ⟨file,_,pair,pair.total x,by simp [terminal,parsed],actual⟩

theorem wrong_result (failed : check ts js x = some false) (shown : terminal ts js x = some y) :
    ∃ f, Corresponds ts js f ∧ Execution ts js f x y ∧ f.Asserts x y false := by
  obtain ⟨file,z,pair,ran,reported,bad⟩ := counterexample failed
  cases Option.some.inj (reported.symm.trans shown)
  exact ⟨file,pair,ran,bad⟩

end ECMA.Closures.Construct
