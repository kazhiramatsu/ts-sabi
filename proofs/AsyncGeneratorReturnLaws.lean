import AsyncGeneratorReturnRead

/- Next requests may be queued before earlier promises settle. Every
   completed response must already match the corresponding prefix. All
   finite primitive schedules can drain and must produce a successful
   terminal return when enough next requests have been made. -/
namespace ECMA.AsyncGenerators.Returns
open Objects Projection
open Generators.Returns (Trace Inputs Describes describe probe_length replies replies_complete
  terminal_member yielded)

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x sent : Int, ∃ values y,
    values ≠ [] ∧ f.Meets x sent y ∧
    ∀ cmds, Closed.Basic cmds → Inputs sent (requests cmds) →
      (∀ t, runFile (readTS ts) f.name x cmds = some t →
        runFile (readJS js) f.name x cmds = some t ∧ Prefix (Yields.root f.code x) cmds t ∧
          Responds t values (.returned (.big y))) ∧
      (∃ t, Drained ts js f x cmds t ∧ Responds t values (.returned (.big y)) ∧
        (t.phase = .completed ↔ values.length < (requests cmds).length))

variable {ts js : List Nat} {f : File} {x sent y : Int} {cmds : List Command} {t : AsyncGenerators.State}

theorem Corresponds.realized (pair : Corresponds ts js f) (x sent : Int) :
    ∃ trace t, Describes sent (f.code.body x .undef) trace ∧
      Drained ts js f x (probes sent trace.values) t ∧ t.phase = .completed ∧
      t.history.map Response.reply = trace.full ∧ DeliveredLast t trace.exit.reply ∧
      terminal ts js x sent = some trace.exit.reply := by
  obtain ⟨trace,summary⟩ := describe (Generators.Returns.Reader.closed pair.1).1 x sent
  obtain ⟨t,done⟩ := pair.total x (basic_probes sent trace.values)
  obtain ⟨actual,phase⟩ := projected_exact summary (inputs_probes sent trace.values) done.checked
  have count := done.completed.count
  rw [requests_probes,probe_length sent summary.nonempty] at count
  have ended := phase done.completed.quiet
  rw [count] at ended
  unfold Responds at actual
  rw [count,replies_complete] at actual
  refine ⟨trace,t,summary,done,ended.mpr (Nat.lt_succ_self _),actual,?_,?_⟩
  · apply delivered_last done.checked
    rw [actual]
    exact trace.last
  · simp [terminal,readPair_iff.mpr pair,Generators.Returns.File.output,summary.found]

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ x sent : Int, f.judge x sent = true := by
  obtain ⟨allowed,closed⟩ := Generators.Returns.Reader.closed pair.1
  constructor
  · rintro ⟨other,matched,verified⟩ x sent
    have same := Option.some.inj (matched.1.symm.trans pair.1)
    subst other
    obtain ⟨trace,summary⟩ := describe allowed x sent
    obtain ⟨values,y,nonempty,ok,every⟩ := verified x sent
    have input := inputs_probes sent values
    obtain ⟨t,done,claimed,_⟩ := (every _ (basic_probes sent values) input).2
    have actual := (projected_exact summary input done.checked).1
    have count := done.completed.count
    rw [requests_probes,probe_length sent nonempty] at count
    unfold Responds at actual claimed
    rw [count,replies_complete] at claimed
    rw [claimed] at actual
    apply (Generators.Returns.File.judge_iff closed summary).mpr
    refine ⟨y,terminal_member trace.values _ (n := t.history.length) ?_,ok⟩
    rw [← actual]
    simp [Generators.Exit.reply]
  · intro verified
    refine ⟨f,pair,?_⟩
    intro x sent
    obtain ⟨trace,summary⟩ := describe allowed x sent
    obtain ⟨y,ending,ok⟩ := (Generators.Returns.File.judge_iff closed summary).mp (verified x sent)
    refine ⟨trace.values,y,summary.nonempty,ok,?_⟩
    intro cmds basic input
    rw [← ending]
    constructor
    · intro t ran
      obtain ⟨also,checked⟩ := pair.prefixRun basic ran
      exact ⟨also,checked,(projected_exact summary input checked).1⟩
    · obtain ⟨t,done⟩ := pair.total x basic
      obtain ⟨actual,endState⟩ := projected_exact summary input done.checked
      rw [← done.completed.count]
      exact ⟨t,done,actual,endState done.completed.quiet⟩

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

theorem counterexample (failed : check ts js x sent = some false) :
    ∃ f, ∃ trace : Trace, ∃ t, Corresponds ts js f ∧ trace.values ≠ [] ∧
      Drained ts js f x (probes sent trace.values) t ∧ t.phase = .completed ∧
      t.history.map Response.reply = trace.full ∧ DeliveredLast t trace.exit.reply ∧
      terminal ts js x sent = some trace.exit.reply ∧ f.Violated x sent trace.exit := by
  obtain ⟨file,parsed,bad⟩ := Option.map_eq_some_iff.mp failed
  have pair := readPair_iff.mp parsed
  obtain ⟨trace,t,summary,done,ended,actual,last,reported⟩ := pair.realized x sent
  exact ⟨file,trace,t,pair,summary.nonempty,done,ended,actual,last,reported,
    Generators.Returns.File.failed (Generators.Returns.Reader.closed pair.1).2 summary bad⟩

-- The witness identifies the last fulfilled iterator-result object,
-- including its visible value and done properties, in the final heap.
theorem wrong_result (failed : check ts js x sent = some false)
    (shown : terminal ts js x sent = some (.ok ⟨.big y,true⟩)) :
    ∃ f values t, Corresponds ts js f ∧ values ≠ [] ∧
      Drained ts js f x (probes sent values) t ∧ t.phase = .completed ∧
      t.history.map Response.reply = values.map yielded ++ [.ok ⟨.big y,true⟩] ∧
      DeliveredLast t (.ok ⟨.big y,true⟩) ∧
      Effect.Evaluates f.labels [] (f.args x sent y) f.post.expr (.ok (.bool false)) := by
  obtain ⟨file,⟨values,exit⟩,state,pair,nonempty,done,ended,actual,last,reported,bad⟩ :=
    counterexample failed
  have same : exit.reply = .ok ⟨.big y,true⟩ := Option.some.inj (reported.symm.trans shown)
  cases exit <;> cases same
  exact ⟨file,values,state,pair,nonempty,done,ended,actual,last,bad⟩

-- A certificate must tie the reported result or abrupt exit to an actual
-- execution, even when the contract is false because the generator throws.
def Failure (ts js : List Nat) (x sent : Int) (reply : ECMA.Generators.Reply) : Prop :=
    ∃ f, ∃ t : Trace, ∃ s, Corresponds ts js f ∧ t.values ≠ [] ∧
      Drained ts js f x (probes sent t.values) s ∧ s.phase = .completed ∧
      s.history.map Response.reply = t.values.map yielded ++ [reply] ∧
      DeliveredLast s reply ∧ t.exit.reply = reply ∧ f.Violated x sent t.exit

theorem failure_of_terminal {reply : ECMA.Generators.Reply}
    (failed : check ts js x sent = some false) (shown : terminal ts js x sent = some reply) :
    Failure ts js x sent reply := by
  obtain ⟨file,t,s,pair,nonempty,run,done,history,last,result,bad⟩ := counterexample failed
  rw [← Option.some.inj (result.symm.trans shown)]
  exact ⟨file,t,s,pair,nonempty,run,done,history,last,rfl,bad⟩

end ECMA.AsyncGenerators.Returns
