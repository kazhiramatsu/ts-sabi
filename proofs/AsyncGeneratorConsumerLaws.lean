import AsyncGeneratorConsumerRead

/- The caller must receive a fulfilled native promise whose bigint
   result satisfies the explicit assertion. Uncaught rejection refutes
   this claim. The actual count of jobs between requests is determined
   by the two programs and input. -/
namespace ECMA.AsyncGenerators.Consumer
open Objects

structure Execution (ts js : List Nat) (f : File) (x : Int) (counts : List Nat)
    (t : AsyncGenerators.State) : Prop where
  source : runFile (readTS ts) f.name x counts = some t
  emitted : runFile (readJS js) f.name x counts = some t
  unique : ∀ ns u, runFile (readJS js) f.name x ns = some u → counts = ns ∧ t = u

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x : Int, ∃ counts t y,
    Execution ts js f x counts t ∧ Settled t (.ok y) ∧ f.Meets x y

variable {ts js : List Nat} {f : File} {x : Int} {t : AsyncGenerators.State}
    {counts : List Nat}

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (x : Int)
    (counts : List Nat) :
    runFile (readTS ts) name x counts = runFile (readJS js) name x counts := by
  rw [pair.1,pair.2]

theorem Corresponds.total (pair : Corresponds ts js f) (x : Int) :
    ∃ ns t result, Execution ts js f x ns t ∧ f.output x = some result ∧ Settled t result := by
  obtain ⟨ns,t,result,ran,projected,settled⟩ :=
    execute_total (Reader.closed pair.1).1 x (f.policy x) (f.init x) (f.fallback x)
  refine ⟨ns,t,result,⟨?_,?_,?_⟩,projected,settled⟩
  · simp [runFile,pair.1,_root_.guard,ran]
  · simp [runFile,pair.2,_root_.guard,ran]
  · intro other u actual
    simp [runFile,pair.2,_root_.guard] at actual
    exact execute_unique ran actual

theorem Corresponds.post_iff (pair : Corresponds ts js f) (x y : Int) :
    f.Meets x y ↔ f.post.eval (f.args x y) = true := by
  have actual := Effect.evaluate_sound (f.post.agrees (f.args x y) (Reader.closed pair.1).2)
  constructor
  · intro proof
    simpa using Effect.Evaluates.unique actual proof
  · intro ok
    rw [ok] at actual
    exact actual

theorem Settled.unique {left right : Result} (a : Settled t left) (b : Settled t right) :
    left = right := by
  have same := Option.some.inj (a.delivered.symm.trans b.delivered)
  cases left <;> cases right <;> cases same <;> rfl

theorem Corresponds.exact (pair : Corresponds ts js f)
    (ran : runFile (readJS js) f.name x counts = some t) :
    ∃ result, Execution ts js f x counts t ∧ f.output x = some result ∧ Settled t result := by
  obtain ⟨_,_,result,both,projected,settled⟩ := pair.total x
  obtain ⟨rfl,rfl⟩ := both.unique _ _ ran
  exact ⟨result,both,projected,settled⟩

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ x : Int, f.judge x = true := by
  constructor
  · rintro ⟨other,matched,verified⟩ x
    obtain rfl := Option.some.inj (matched.1.symm.trans pair.1)
    obtain ⟨_,_,y,ran,fulfilled,proof⟩ := verified x
    obtain ⟨_,_,projected,settled⟩ := pair.exact ran.emitted
    cases settled.unique fulfilled
    simp [File.judge,projected,(pair.post_iff x y).mp proof]
  · intro valid
    refine ⟨f,pair,?_⟩
    intro x
    obtain ⟨ns,t,result,both,projected,settled⟩ := pair.total x
    have ok := valid x
    cases result with
    | error => simp [File.judge,projected] at ok
    | ok y =>
      refine ⟨ns,t,y,both,settled,(pair.post_iff x y).mpr ?_⟩
      simpa [File.judge,projected] using ok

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

def File.Violated (f : File) (x : Int) : Result → Prop
  | .error _ => True
  | .ok n => Effect.Evaluates [f.postInput,f.postResult] [] (f.args x n) f.post.expr
      (.ok (.bool false))

theorem counterexample (failed : check ts js x = some false) :
    ∃ f ns t result, Corresponds ts js f ∧ Execution ts js f x ns t ∧
      Settled t result ∧ f.Violated x result := by
  obtain ⟨file,parsed,invalid⟩ := Option.map_eq_some_iff.mp failed
  have pair := readPair_iff.mp parsed
  obtain ⟨ns,t,result,both,projected,settled⟩ := pair.total x
  refine ⟨file,ns,t,result,pair,both,settled,?_⟩
  cases result with
  | error => trivial
  | ok y =>
    have wrong : file.post.eval (file.args x y) = false := by
      simpa [File.judge,projected] using invalid
    have actual := Effect.evaluate_sound
      (file.post.agrees (file.args x y) (Reader.closed pair.1).2)
    rw [wrong] at actual
    exact actual

end ECMA.AsyncGenerators.Consumer
