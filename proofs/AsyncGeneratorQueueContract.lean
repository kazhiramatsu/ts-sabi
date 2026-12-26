import AsyncGeneratorQueueRead

namespace ECMA.AsyncGenerators.Queued
open Objects

def check (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.judge x
def terminal (ts js : List Nat) (x : Int) := (readPair ts js).bind fun f => f.output x
def actual (ts js : List Nat) (x : Int) (i : Nat) := (terminal ts js x).bind (·[i]?)
def claimed (ts js : List Nat) (x : Int) (i : Nat) :=
  (readPair ts js).bind fun f => (f.required x)[i]?

def runFile (reading : Option File) (name : Ident) (x : Int) (jobs : Nat) := do
  let f ← reading
  _root_.guard (f.name == name)
  f.run x jobs

structure Witness (ts js : List Nat) (f : File) (x : Int) (answers : List Answer) : Prop where
  shape : 0 < f.calls.length ∧ f.calls.length ≤ 4294967295 ∧ f.calls.length = f.post.length
  sources : ∀ jobs, runFile (readTS ts) f.name x jobs = f.run x jobs
  emitted : ∀ jobs, runFile (readJS js) f.name x jobs = f.run x jobs
  delivered : Delivers f x answers

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x, Witness ts js f x (f.required x)

variable {ts js : List Nat} {f : File} {x : Int} {answers : List Answer}
    {i : Nat} {a b : Answer}

theorem Corresponds.execution (pair : Corresponds ts js f) (name : Ident) (x : Int) (jobs : Nat) :
    runFile (readTS ts) name x jobs = runFile (readJS js) name x jobs := by
  rw [pair.1,pair.2]

theorem Corresponds.witness (pair : Corresponds ts js f) (out : f.output x = some answers) :
    Witness ts js f x answers := by
  refine ⟨Reader.shape pair.1,?_,?_,delivers_iff.mpr out⟩ <;>
    intro jobs <;> simp [runFile,pair.1,pair.2,_root_.guard]

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ x, f.judge x = true := by
  constructor
  · rintro ⟨g,other,verified⟩ x
    obtain rfl : g = f := Option.some.inj (other.1.symm.trans pair.1)
    exact decide_eq_true (delivers_iff.mp (verified x).delivered)
  · intro verified
    exact ⟨f,pair,fun x => pair.witness (of_decide_eq_true (verified x))⟩

theorem verify (parsed : readPair ts js = some f) (verified : ∀ x : Int, f.judge x = true) :
    ProgramCorrect ts js := (readPair_iff.mp parsed).correct.mpr verified

theorem program_iff : ProgramCorrect ts js ↔ ∀ x : Int, check ts js x = some true := by
  constructor
  · rintro ⟨g,pair,proof⟩ x
    simp [check,readPair_iff.mpr pair,pair.correct.mp ⟨g,pair,proof⟩ x]
  · intro proof
    cases parsed : readPair ts js with
    | none => simpa [check,parsed] using proof 0
    | some g =>
      apply verify parsed
      intro x
      simpa [check,parsed] using proof x

theorem failed_at (x : Int) (failed : check ts js x = some false) : ¬ ProgramCorrect ts js := by
  intro proof
  rw [program_iff.mp proof x] at failed
  contradiction

-- The result at i is observed on the very promise stored at index i
-- when the wrapper returned. Its identity survives every intervening job.
def VisibleAt (ts js : List Nat) (f : File) (x : Int) (i : Nat) (a : Answer) :=
  ∃ refs initial jobs t p,
    f.apply x = some (refs,initial) ∧ (array refs).own (.index i) = some (Dense.data (.ref p)) ∧
    runFile (readTS ts) f.name x jobs = some t ∧ runFile (readJS js) f.name x jobs = some t ∧
    Closed.Completed (f.commands x) t ∧
    ∀ hooks, observe hooks t.world p = some (.settled a.reply)

theorem Witness.visible (witness : Witness ts js f x answers) (found : answers[i]? = some a) :
    VisibleAt ts js f x i a := by
  obtain ⟨refs,initial,jobs,t,issued,_,_,_,ran,done,_,visible,_⟩ := witness.delivered
  have inspected (hooks : Hooks) := congrArg (fun xs => xs[i]?) (visible hooks)
  simp only [observations,List.getElem?_map,found,Option.map_some] at inspected
  cases hit : refs[i]? with
  | none =>
    have bad := inspected (fun _ _ _ => unsupported)
    rw [hit] at bad
    contradiction
  | some p =>
    refine ⟨refs,initial,jobs,t,p,issued,array_index hit,
      (witness.sources _).trans ran,(witness.emitted _).trans ran,done,?_⟩
    intro hooks
    simpa [hit] using inspected hooks

theorem actual_visible (shown : actual ts js x i = some a) :
    ∃ f answers, Corresponds ts js f ∧ Witness ts js f x answers ∧
      answers[i]? = some a ∧ VisibleAt ts js f x i a := by
  obtain ⟨replies,decoded,found⟩ := Option.bind_eq_some_iff.mp shown
  obtain ⟨g,parsed,out⟩ := Option.bind_eq_some_iff.mp decoded
  have pair := readPair_iff.mp parsed
  have witness := pair.witness out
  exact ⟨g,replies,pair,witness,found,witness.visible found⟩

theorem wrong_at (shown : actual ts js x i = some a) (required : claimed ts js x i = some b)
    (different : a ≠ b) :
    ¬ ProgramCorrect ts js ∧
      ∃ f, Corresponds ts js f ∧ VisibleAt ts js f x i a ∧ (f.required x)[i]? = some b := by
  obtain ⟨g,answers,pair,witness,observed,shown⟩ := actual_visible shown
  have claim : (g.required x)[i]? = some b := by
    simpa [claimed,readPair_iff.mpr pair] using required
  refine ⟨?_,g,pair,shown,claim⟩
  intro correct
  have accepted : g.output x = some (g.required x) := of_decide_eq_true (pair.correct.mp correct x)
  have equal := Option.some.inj ((delivers_iff.mp witness.delivered).symm.trans accepted)
  rw [equal,claim] at observed
  exact different (Option.some.inj observed.symm)

end ECMA.AsyncGenerators.Queued
