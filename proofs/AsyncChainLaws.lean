import AsyncChainRun

namespace ECMA.AsyncChains
open Objects Promises PromiseChains

structure Completed (out : PromiseChains.Result) (n : Nat) (report : Report) : Prop where
  status : report.final.world.promises report.target = some (.settled out.outcome)
  idle : report.final.world.jobs = []
  count : report.depths.length = n

section
variable {i : Nat} {input : PromiseChains.Result} {o : Outer} {last : List Reaction}
    {chain : List Stage} {entered : AsyncFunctions.State} {c : Control} {t : Segment}

private theorem complete (h : Host) (out : PromiseChains.Result)
    (ok : Frame i [] last input o t.world) (unused : o.locked = false) :
    ∃ s, forward h o.pair out.outcome {t.world with jobs := []} = some s ∧
      s.promises (promise o.index) = some (.settled out.outcome) ∧ s.jobs = [] := by
  let w := {t.world with jobs := []}
  have fresh : w.cells o.pair.cell = some (o.pair.promise,false) := unused ▸ ok.outer.cell
  refine ⟨_,Finally.completes h out fresh (rs := []) ok.outer.promise,?_,rfl⟩
  simp [Finally.complete,Outer.pair,Promises.State.record]

theorem finish_wait (h : Host) (env : Effect.Store) (waited : c.waited = true)
    (saved : entered.suspended 0 = some ⟨o.pair,c.resume env⟩)
    (valid : 0 < entered.nextTag) (ok : Frame i [] [.resume 0] input o t.world)
    (unused : o.locked = false) (queued : t.world.jobs = [.reaction (.resume 0) input.outcome]) :
    ∃ report, finish h (promise o.index) entered t = some report ∧
      Completed (c.eval env input) (t.depths.length+1) report ∧
      AsyncFunctions.Gone report.final 0 := by
  let out := c.restore env (c.recover env input)
  obtain ⟨s,done,status,idle⟩ := complete h out ok unused
  let before := {entered with world := {t.world with jobs := []}}
  let final := {before.clear 0 with world := s}
  have resumed : AsyncFunctions.deliver h 0 input.outcome before = some final := by
    rw [AsyncFunctions.resume_waiting (s := before) valid saved]
    change AsyncFunctions.runSegment h o.pair (c.resume env input.outcome) (before.clear 0) = _
    rw [Control.continued,AsyncFunctions.runSegment,exit_outcome]
    change (do
      let world ← forward h o.pair out.outcome {t.world with jobs := []}
      return {before.clear 0 with world}) = _
    rw [done]
    rfl
  have finalStep : AsyncFunctions.step h {entered with world := t.world} = some (final,none) := by
    simp only [AsyncFunctions.step,step_resume h queued,Option.bind_eq_bind,Option.bind_some]
    change AsyncFunctions.route h before (some (0,input.outcome)) = _
    have present : (before.suspended 0).isSome := by simp [before,saved]
    simp [AsyncFunctions.route,present,resumed]
  refine ⟨⟨promise o.index,final,t.depths ++ [t.world.jobs.length]⟩,by simp [finish,finalStep],
    ⟨by rw [Control.eval,ite_eq_left waited]; exact status,idle,by simp⟩,
    ⟨valid,by simp [final,AsyncFunctions.State.clear]⟩⟩

theorem finish_bare (h : Host) (entered : AsyncFunctions.State)
    (ok : Frame i [] [.adopt o.pair] input o t.world) (unused : o.locked = false)
    (queued : t.world.jobs = [.reaction (.adopt o.pair) input.outcome]) :
    ∃ report, finish h (promise o.index) entered t = some report ∧
      Completed input (t.depths.length+1) report := by
  obtain ⟨s,done,status,idle⟩ := complete h input ok unused
  have adopted : Promises.step h t.world = some (s,none) := by
    simp [Promises.step,queued,dispatch,done]
  refine ⟨⟨promise o.index,{entered with world := s},t.depths ++ [t.world.jobs.length]⟩,
    by simp [finish,AsyncFunctions.step,adopted,AsyncFunctions.route],status,idle,by simp⟩

theorem total (env : Effect.Store) (input : PromiseChains.Result)
    (allowed : c.permits chain = true) :
    ∃ report, run env input chain c = some report ∧
      Completed (c.eval env (Sequence.eval env input chain)) (steps env chain c) report := by
  let links := chain.map Stage.link
  let h := host env links
  obtain ⟨s,created,ready⟩ := installed env input (chain.map Stage.link)
  cases waits : c.waited with
  | true =>
    obtain ⟨e,started,valid,saved,ok,queued⟩ := begin_wait env waits ready
    obtain ⟨t,ran,len,terminal,order⟩ := stages_finish env (links := links)
      (fun j => by simp [links]) ok queued
    obtain ⟨report,done,spec,_⟩ := finish_wait h env waits saved valid terminal rfl order
    refine ⟨report,?_,by simpa [steps,waits,len] using spec⟩
    simp only [run,_root_.guard,allowed,↓reduceIte,created,started,
      Option.bind_eq_bind,Option.bind_some,progress,waits]
    change (do
      let segment ← stages env links chain e.world
      finish h (promise s.next) e segment) = _
    rw [ran]
    exact done
  | false =>
    have permitted : c.transparent = true ∧ directHead chain = true := by
      simpa [Control.permits,waits] using allowed
    obtain ⟨e,started,ok,queued⟩ := begin_bare env waits permitted.1 ready
    obtain ⟨t,cell,ran,len,terminal,order⟩ := direct_finish env permitted.2 ok queued
    obtain ⟨report,done,spec⟩ := finish_bare (o := ⟨s.next,cell,false⟩) (t := t)
      (i := chain.length) (input := Sequence.eval env input chain) h e terminal rfl order
    refine ⟨report,?_,?_⟩
    · simp only [run,_root_.guard,allowed,↓reduceIte,created,started,
        Option.bind_eq_bind,Option.bind_some,progress,waits,Bool.false_eq_true]
      change (do
        let segment ← direct env links chain e.world
        finish h (promise s.next) e segment) = _
      rw [ran]
      exact done
    · simp [steps,waits,Control.eval]
      rw [len] at spec
      exact spec

end
end ECMA.AsyncChains
