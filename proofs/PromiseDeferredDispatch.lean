import PromiseRaceRead

namespace ECMA.Promises.Deferred.Entry

def check (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.judge x
def terminal (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.output x
def required (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.required x

def Evidence (ts js : List Nat) (f : File) (x : Int) (answer : Answer) : Prop :=
  match f.stages with
  | [] => Deferred.Witness ts js f.body x answer
  | stages => f.body.method = .race ∧ PromiseRace.Execution
      (environment f.body.param x) (f.body.early x) (f.body.late x) stages answer

structure Witness (ts js : List Nat) (f : File) (x : Int) (answer : Answer) : Prop where
  calculations : f.body.Calculates x
  source : runFile (readTS ts) f.name x = some answer
  emitted : runFile (readJS js) f.name x = some answer
  evidence : Evidence ts js f x answer

def PendingForever (f : File) (x : Int) : Prop :=
  match f.stages with
  | [] => ∃ t, mixedExecute f.body.method (f.body.early x) (f.body.late x) (f.body.jobs x) = some t ∧
      Combinators.Source.PendingForever arena t
  | stages => ∃ r, PromiseRace.run (environment f.body.param x) (f.body.early x)
      (f.body.late x) stages = some r ∧
      r.final.world.promises (PromiseRace.target stages) = some (.pending []) ∧
      ∀ host, Promises.step host r.final.world = none

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x : Int, Witness ts js f x (f.required x)

variable {ts js : List Nat} {f : File} {x : Int} {answer : Answer}

theorem Corresponds.execution (pair : Corresponds ts js f) (name : Ident) (x : Int) :
    runFile (readTS ts) name x = runFile (readJS js) name x := by
  rw [pair.1,pair.2]

theorem Corresponds.witness (pair : Corresponds ts js f) (x : Int) :
    Witness ts js f x (f.output x) := by
  have completed : runFile (readJS js) f.name x = some (f.output x) := by
    simp [runFile,pair.2,_root_.guard,f.performs]
  refine ⟨f.body.calculates x,(pair.execution _ _).trans completed,completed,?_⟩
  obtain ⟨body,stages⟩ := f
  cases stages with
  | nil =>
    have base := Deferred.readPair_iff.mp (direct_pair.mp (readPair_iff.mpr pair))
    exact base.witness x
  | cons stage rest =>
    simp only [Evidence,File.output,PromiseRace.predicted_eq]
    exact ⟨race_only pair.1 (by simp),PromiseRace.total ..⟩

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ x, f.judge x = true := by
  constructor
  · rintro ⟨g,other,proof⟩ x
    obtain rfl : g = f := Option.some.inj (other.1.symm.trans pair.1)
    have eq := Option.some.inj ((other.witness x).emitted.symm.trans (proof x).emitted)
    exact decide_eq_true eq
  · intro proof
    refine ⟨f,pair,?_⟩
    intro x
    have eq : f.output x = f.required x := of_decide_eq_true (proof x)
    rw [← eq]
    exact pair.witness x

-- A direct certificate remains valid under the combined entry point
-- and vice versa. The old evidence is retained by Witness.evidence.
theorem direct_program {body : Deferred.File} (pair : Deferred.Corresponds ts js body) :
    ProgramCorrect ts js ↔ Deferred.ProgramCorrect ts js := by
  have direct := readPair_iff.mp (direct_pair.mpr (Deferred.readPair_iff.mpr pair))
  rw [direct.correct,pair.correct]
  rfl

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
  | some g =>
    have pair := readPair_iff.mp parsed
    exact ⟨g,pair,pair.witness x,by simpa [check,parsed,File.judge] using failed⟩

theorem wrong_result (failed : check ts js x = some false)
    (shown : terminal ts js x = some answer) :
    ∃ f, Corresponds ts js f ∧ Witness ts js f x answer ∧ answer ≠ f.required x := by
  obtain ⟨g,pair,witness,bad⟩ := counterexample failed
  simp only [terminal,readPair_iff.mpr pair,Option.map_some,Option.some.injEq] at shown
  exact shown ▸ ⟨g,pair,witness,bad⟩

theorem pending_result (shown : terminal ts js x = some .pending) :
    check ts js x = some false ∧ ∃ f, Corresponds ts js f ∧ PendingForever f x := by
  cases parsed : readPair ts js with
  | none => simp [terminal,parsed] at shown
  | some g =>
    have pair := readPair_iff.mp parsed
    have status : g.output x = .pending := by simpa [terminal,parsed] using shown
    have bad : g.output x ≠ g.required x := by
      rw [status]
      exact Ne.symm (g.body.post.terminates _)
    refine ⟨by simp [check,parsed,File.judge,bad],g,pair,?_⟩
    have proof := (pair.witness x).evidence
    rw [status] at proof
    unfold Evidence at proof
    unfold PendingForever
    cases eq : g.stages with
    | nil =>
      rw [eq] at proof
      obtain ⟨r,t,reg,ran,_,_,_,_,forever⟩ := proof.mixed.run
      rw [mixed_registration] at reg
      cases reg
      change mixedExecute _ _ _ (history (g.body.commands x)).world.jobs.length = _ at ran
      rw [(queued _).1] at ran
      exact ⟨t,ran,forever rfl⟩
    | cons stage rest =>
      rw [eq] at proof
      obtain ⟨r,ran,seen⟩ := proof.2
      exact ⟨r,ran,seen.pending rfl⟩

end ECMA.Promises.Deferred.Entry
