import ClosureRead

/- Both executions include all call frames, mutations visible to retained
   closures, function identities and the complete ordered call trace. A
   successful check demands a bigint return satisfying the actual source
   assertion. Unsupported evaluations have no transition or witness. -/
namespace ECMA.Closures
open Objects

def File.args (f : File) (x y : Int) : Effect.Store :=
  Effect.put (Effect.put (fun _ => 0) f.postInput x) f.postResult y

def File.Meets (f : File) (x y : Int) : Prop :=
  Effect.Evaluates [f.postInput,f.postResult] [] (f.args x y) f.post.expr (.ok (.bool true))

def File.output (f : File) (x : Int) := (f.execute x).map Prod.snd

def File.accepts (f : File) (x : Int) : Except Abrupt Val → Bool
  | .ok (.prim (.big y)) => f.post.eval (f.args x y)
  | _ => false

def File.judge (f : File) (x : Int) := (f.output x).map (f.accepts x)

def check (ts js : List Nat) (x : Int) := (readPair ts js).bind fun f => f.judge x

def runFile (reading : Option File) (name : Ident) (x : Int) : Option Step := do
  let f ← reading
  _root_.guard (f.name == name)
  f.execute x

structure Execution (ts js : List Nat) (f : File) (x : Int) (s : Step) : Prop where
  source : runFile (readTS ts) f.name x = some s
  emitted : runFile (readJS js) f.name x = some s

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x : Int, ∃ m y,
    Execution ts js f x (m,.ok (.big y)) ∧ f.Meets x y

variable {ts js : List Nat} {f : File} {x : Int} {s : Step}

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

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (x : Int) :
    runFile (readTS ts) name x = runFile (readJS js) name x := by
  rw [pair.1,pair.2]

theorem Corresponds.exec_iff (pair : Corresponds ts js f) :
    Execution ts js f x s ↔ f.execute x = some s := by
  constructor
  · intro proof
    simpa [runFile,pair.1,_root_.guard] using proof.source
  · intro actual
    constructor <;> simp [runFile,pair.1,pair.2,_root_.guard,actual]

theorem Execution.unique {a b : Step} (first : Execution ts js f x a)
    (second : Execution ts js f x b) : a = b :=
  Option.some.inj (first.emitted.symm.trans second.emitted)

theorem Corresponds.post_iff (pair : Corresponds ts js f) (x y : Int) :
    f.Meets x y ↔ f.post.eval (f.args x y) = true := by
  have actual := Effect.evaluate_sound (f.post.agrees (f.args x y) (Reader.closed pair.1))
  constructor
  · intro proof
    simpa using Effect.Evaluates.unique actual proof
  · intro ok
    rw [ok] at actual
    exact actual

theorem Corresponds.accepts_iff (pair : Corresponds ts js f) (x : Int)
    (result : Except Abrupt Val) :
    f.accepts x result = true ↔ ∃ y, result = .ok (.big y) ∧ f.Meets x y := by
  cases result with
  | error => simp [File.accepts]
  | ok v =>
    cases v with
    | ref => simp [File.accepts,Val.big]
    | prim p => cases p <;> simp [File.accepts,Val.big,pair.post_iff]

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ x : Int, f.judge x = some true := by
  constructor
  · rintro ⟨other,matched,verified⟩ x
    obtain rfl := Option.some.inj (matched.1.symm.trans pair.1)
    obtain ⟨m,y,both,proof⟩ := verified x
    have ran := pair.exec_iff.mp both
    simp [File.judge,File.output,ran,File.accepts,Val.big,(pair.post_iff x y).mp proof]
  · intro valid
    refine ⟨f,pair,?_⟩
    intro x
    obtain ⟨result,produced,accepted⟩ := Option.map_eq_some_iff.mp (valid x)
    obtain ⟨⟨m,out⟩,ran,rfl⟩ := Option.map_eq_some_iff.mp produced
    obtain ⟨y,same,post⟩ := (pair.accepts_iff x out).mp accepted
    subst out
    exact ⟨m,y,pair.exec_iff.mpr ran,post⟩

theorem verify (parsed : readPair ts js = some f) (verified : ∀ x : Int, f.judge x = some true) :
    ProgramCorrect ts js := (readPair_iff.mp parsed).correct.mpr verified

theorem program_iff : ProgramCorrect ts js ↔ ∀ x : Int, check ts js x = some true := by
  constructor
  · rintro ⟨file,pair,proof⟩ x
    simp [check,readPair_iff.mpr pair,pair.correct.mp ⟨file,pair,proof⟩ x]
  · intro accepted
    obtain ⟨file,parsed,_⟩ := Option.bind_eq_some_iff.mp (accepted 0)
    apply verify parsed
    intro x
    simpa [check,parsed] using accepted x

theorem failed_at (x : Int) (failed : check ts js x = some false) : ¬ ProgramCorrect ts js := by
  intro valid
  rw [program_iff.mp valid x] at failed
  contradiction

def File.Violated (f : File) (x : Int) : Except Abrupt Val → Prop
  | .ok (.prim (.big y)) => Effect.Evaluates [f.postInput,f.postResult] [] (f.args x y)
      f.post.expr (.ok (.bool false))
  | _ => True

theorem counterexample (failed : check ts js x = some false) :
    ∃ f m result, Corresponds ts js f ∧ Execution ts js f x (m,result) ∧ f.Violated x result := by
  obtain ⟨file,parsed,invalid⟩ := Option.bind_eq_some_iff.mp failed
  have pair := readPair_iff.mp parsed
  obtain ⟨result,produced,wrong⟩ := Option.map_eq_some_iff.mp invalid
  obtain ⟨⟨m,out⟩,ran,rfl⟩ := Option.map_eq_some_iff.mp produced
  refine ⟨file,m,out,pair,pair.exec_iff.mpr ran,?_⟩
  change file.accepts x out = false at wrong
  cases out with
  | error => trivial
  | ok v =>
    cases v with
    | ref => trivial
    | prim p =>
      cases p <;> try trivial
      rename_i y
      rw [File.accepts] at wrong
      have actual := Effect.evaluate_sound (file.post.agrees (file.args x y) (Reader.closed pair.1))
      rw [wrong] at actual
      exact actual

end ECMA.Closures
