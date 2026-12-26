import GeneratorReturnRead

/- A valid source pair must have an actual nonempty sequence of yields
   followed by a successful bigint return. Every next-only prefix sees
   the corresponding portion of that sequence. The operational guarantee
   uses the generator's resume relation and both actual text decoders. -/
namespace ECMA.Generators.Returns
open Objects

structure Execution (ts js : List Nat) (f : File) (x : Int) (h : Heap)
    (qs : List Request) (rs : List Reply) (s : State) : Prop where
  source : runFile (readTS ts) f.name x h qs = some ⟨s,h,rs,[]⟩
  emitted : runFile (readJS js) f.name x h qs = some ⟨s,h,rs,[]⟩
  history : History h (f.generator.start x) qs rs s
  idle : Idle s

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x sent : Int, ∃ values y,
    values ≠ [] ∧ f.Meets x sent y ∧ ∀ h qs, Inputs sent qs → ∃ s,
      Execution ts js f x h qs (replies values (.returned (.big y)) qs.length) s ∧
      (s = .completed ↔ values.length < qs.length)

variable {ts js : List Nat} {f : File} {x sent y : Int}

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (x : Int)
    (h : Heap) (qs : List Request) :
    runFile (readTS ts) name x h qs = runFile (readJS js) name x h qs := by rw [pair.1,pair.2]

-- Execution remains defined for arbitrary injected operations, too.
theorem Corresponds.total (pair : Corresponds ts js f) (x : Int) (h : Heap) (qs : List Request) :
    ∃ rs s, Execution ts js f x h qs rs s := by
  have start : Idle (f.generator.start x) := .start (f.code.pure x .undef)
  obtain ⟨rs,s,history,last⟩ := start.total h qs
  have ran : runFile (some f) f.name x h qs = some ⟨s,h,rs,[]⟩ := by
    simpa [runFile,Generators.runFile,File.generator,Generators.File.start] using history.drive
  exact ⟨rs,s,by rw [pair.1]; exact ran,by rw [pair.2]; exact ran,history,last⟩

theorem Corresponds.exact (pair : Corresponds ts js f) {h : Heap} {qs : List Request}
    {rs : List Reply} {s : State}
    (ran : drive (f.generator.start x) h qs = some ⟨s,h,rs,[]⟩) : Execution ts js f x h qs rs s := by
  obtain ⟨_,_,both⟩ := pair.total x h qs
  cases Option.some.inj (both.history.drive.symm.trans ran)
  exact both

theorem Corresponds.realized (pair : Corresponds ts js f) (x sent : Int) (h : Heap) :
    ∃ t, Describes sent (f.code.body x .undef) t ∧
      Execution ts js f x h (probe sent t.values) t.full .completed ∧
      terminal ts js x sent = some t.exit.reply := by
  obtain ⟨t,summary⟩ := describe (Reader.closed pair.1).1 x sent
  refine ⟨t,summary,pair.exact (summary.probe_run h),?_⟩
  simp [terminal,readPair_iff.mpr pair,File.output,summary.found]

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ x sent : Int, f.judge x sent = true := by
  obtain ⟨allowed,closed⟩ := Reader.closed pair.1
  constructor
  · rintro ⟨other,matched,verified⟩ x sent
    have same := Option.some.inj (matched.1.symm.trans pair.1)
    subst other
    obtain ⟨t,summary⟩ := describe allowed x sent
    obtain ⟨values,y,nonempty,ok,every⟩ := verified x sent
    obtain ⟨s,both,_⟩ := every (fun _ => {}) _ (probe_inputs sent values)
    apply (File.judge_iff closed summary).mpr
    refine ⟨y,summary.terminal (probe_inputs sent values) both.history.drive ?_,ok⟩
    simp [probe_length sent nonempty,replies_complete,Exit.reply]
  · intro verified
    refine ⟨f,pair,?_⟩
    intro x sent
    obtain ⟨t,summary⟩ := describe allowed x sent
    obtain ⟨y,ending,ok⟩ := (File.judge_iff closed summary).mp (verified x sent)
    refine ⟨t.values,y,summary.nonempty,ok,?_⟩
    intro h qs input
    obtain ⟨s,ran,ended⟩ := summary.drive h input
    rw [Trace.replies,ending] at ran
    exact ⟨s,pair.exact ran,ended⟩

theorem verify (parsed : readPair ts js = some f) (verified : ∀ x sent : Int, f.judge x sent = true) :
    ProgramCorrect ts js := (readPair_iff.mp parsed).correct.mpr verified

theorem program_iff : ProgramCorrect ts js ↔ ∀ x sent : Int, check ts js x sent = some true := by
  constructor
  · rintro ⟨file,pair,proof⟩ x sent
    simp [check,readPair_iff.mpr pair,pair.correct.mp ⟨file,pair,proof⟩ x sent]
  · intro accepted
    obtain ⟨file,parsed,_⟩ := Option.map_eq_some_iff.mp (accepted 0 0)
    apply verify parsed
    intro x sent
    simpa [check,parsed] using accepted x sent

theorem failed_at (x sent : Int) (failed : check ts js x sent = some false) :
    ¬ ProgramCorrect ts js := by
  intro valid
  rw [program_iff.mp valid x sent] at failed
  contradiction

theorem counterexample (failed : check ts js x sent = some false) (h : Heap) :
    ∃ f, ∃ t : Trace, Corresponds ts js f ∧ t.values ≠ [] ∧
      Execution ts js f x h (probe sent t.values) t.full .completed ∧
      terminal ts js x sent = some t.exit.reply ∧ f.Violated x sent t.exit := by
  obtain ⟨file,parsed,bad⟩ := Option.map_eq_some_iff.mp failed
  have pair := readPair_iff.mp parsed
  obtain ⟨t,summary,both,reported⟩ := pair.realized x sent h
  exact ⟨file,t,pair,summary.nonempty,both,reported,
    File.failed (Reader.closed pair.1).2 summary bad⟩

-- The displayed bigint is the last actual done=true result and makes
-- the source assertion evaluate to false on the supplied sent value.
theorem wrong_result (failed : check ts js x sent = some false)
    (shown : terminal ts js x sent = some (.ok ⟨.big y,true⟩)) (h : Heap) :
    ∃ f values, Corresponds ts js f ∧ values ≠ [] ∧
      Execution ts js f x h (probe sent values)
        (values.map yielded ++ [.ok ⟨.big y,true⟩]) .completed ∧
      Effect.Evaluates f.labels [] (f.args x sent y) f.post.expr (.ok (.bool false)) := by
  obtain ⟨file,⟨values,exit⟩,pair,nonempty,both,reported,bad⟩ := counterexample failed h
  have same : exit.reply = .ok ⟨.big y,true⟩ := Option.some.inj (reported.symm.trans shown)
  cases exit <;> cases same
  exact ⟨file,values,pair,nonempty,both,bad⟩

-- A certificate must tie the reported result or abrupt exit to an actual
-- execution, even when the contract is false because the generator throws.
def Failure (ts js : List Nat) (x sent : Int) (reply : ECMA.Generators.Reply) : Prop :=
    ∀ h, ∃ f, ∃ t : Trace, Corresponds ts js f ∧ t.values ≠ [] ∧
      Execution ts js f x h (probe sent t.values) (t.values.map yielded ++ [reply]) .completed ∧
      t.exit.reply = reply ∧ f.Violated x sent t.exit

theorem failure_of_terminal {reply : ECMA.Generators.Reply}
    (failed : check ts js x sent = some false) (shown : terminal ts js x sent = some reply) :
    Failure ts js x sent reply := by
  intro h
  obtain ⟨file,t,pair,nonempty,run,result,bad⟩ := counterexample failed h
  rw [← Option.some.inj (result.symm.trans shown)]
  exact ⟨file,t,pair,nonempty,run,rfl,bad⟩

end ECMA.Generators.Returns
