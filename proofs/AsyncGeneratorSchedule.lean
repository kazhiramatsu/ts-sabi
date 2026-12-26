import AsyncGeneratorHistory

/- Projection is invariant under interleaved calls and job dispatches.
   The completed prefix determines all of its replies. The remaining
   requests are still pending, retain their unclaimed resolving functions,
   and keep their insertion order. -/
namespace ECMA.AsyncGenerators.Projection
open Objects ECMA.AsyncGenerators.Closed
open Generators (Request Reply Code History)

section
variable {root sync : Generators.State} {r : Runtime} {phase : Phase} {e : Entry}
    {s t : AsyncGenerators.State} {req : Request} {p : Ref} {commands : List Command}

theorem enqueue_match (path : Path root sync r)
    (out : Results r (phase.queue ++ [e])) (mem : Memory r (phase.queue ++ [e]))
    (matched : PhaseMatch phase r.world.jobs sync) (ran : enqueue {} phase e r = some t) :
    Projected root t := by
  generalize jobs : r.world.jobs = js at matched
  cases matched with
  | start ok =>
    have basic := (mem.slots e (.head _)).basic
    exact drive_match (q := []) path out mem jobs (matches_initial ok basic) ran
  | suspended all =>
    have basic := (mem.slots e (.head _)).basic
    exact drive_match (q := []) path out mem jobs (matches_resume all basic) ran
  | done =>
    have basic := (mem.slots e (.head _)).basic
    exact drive_match (q := []) path out mem jobs (matches_closed basic) ran
  | executing ok =>
    cases ran
    refine ⟨out,_,path,?_⟩
    change PhaseMatch _ r.world.jobs _
    rw [jobs]
    exact .executing ok
  | returning ok =>
    cases ran
    refine ⟨out,_,path,?_⟩
    change PhaseMatch _ r.world.jobs _
    rw [jobs]
    exact .returning ok

theorem Projected.send (proj : Projected root s) (valid : Valid s) (basic : BasicRequest req)
    (sent : AsyncGenerators.send {} req s = some (p,t)) : Projected root t := by
  obtain ⟨sync,path,matched⟩ := proj.path
  rw [AsyncGenerators.send,valid.memory.create] at sent
  obtain ⟨_,enqueued,hit⟩ := Option.bind_eq_some_iff.mp
    (show (do some (s.nextRef, ← enqueue {} s.phase (inserted s.toRuntime req)
      (reserved s.toRuntime))) = some (p,t) from sent)
  cases hit
  exact enqueue_match path.reserved (proj.results.reserve valid.memory req)
    (valid.memory.reserve basic) matched enqueued

theorem Projected.step (proj : Projected root s) (valid : Valid s)
    (ran : AsyncGenerators.step {} s = some t) : Projected root t := by
  obtain ⟨r,phase⟩ := s
  obtain ⟨out,sync,path,matched⟩ := proj
  change PhaseMatch phase r.world.jobs sync at matched
  change Results r phase.queue at out
  have mem : Memory r phase.queue := valid.memory
  generalize jobs : r.world.jobs = js at matched
  cases matched with
  | start | suspended | done =>
    simp [AsyncGenerators.step,Promises.step,jobs] at ran
  | @executing k _ tag head tail v ok =>
    rw [AsyncGenerators.step,Promises.step_resume {} (s := r.world) jobs] at ran
    simp only [Option.bind_eq_bind,Option.bind_some,deliver,↓reduceIte] at ran
    exact drive_match (e := head) (q := tail) path.clear out.clear mem.clear rfl (.body ok) ran
  | @returning v _ tag head tail ok =>
    rw [AsyncGenerators.step,Promises.step_resume {} (s := r.world) jobs] at ran
    simp only [Option.bind_eq_bind,Option.bind_some,deliver,↓reduceIte] at ran
    exact drive_match (e := head) (q := tail) path.clear out.clear mem.clear rfl (.body ok) ran

theorem Projected.run (proj : Projected root s) (valid : Valid s)
    (basic : Basic commands) (ran : AsyncGenerators.run {} commands s = some t) :
    Projected root t ∧ Valid t := by
  induction commands generalizing s with
  | nil => cases ran; exact ⟨proj,valid⟩
  | cons cmd rest ih =>
    cases cmd with
    | request req =>
      have allowed := basic req (.head _)
      obtain ⟨mid,sent,good⟩ := valid.send_total allowed
      rw [AsyncGenerators.run,sent] at ran
      exact ih (proj.send valid allowed sent) good (fun q mem => basic q (.tail _ mem)) ran
    | job =>
      rw [AsyncGenerators.run] at ran
      obtain ⟨mid,stepped,later⟩ := Option.bind_eq_some_iff.mp ran
      have busy : s.world.jobs ≠ [] := by
        intro idle
        simp [AsyncGenerators.step,Promises.step,idle] at stepped
      obtain ⟨u,job,good,_⟩ := valid.busy busy
      cases Option.some.inj (stepped.symm.trans job)
      exact ih (proj.step valid stepped) good basic later

theorem initial_projection {a : Body} {b : Generators.Body}
    (aligned : Aligned a b) (first : Ref) : Projected (.suspendedStart b) (start a first) :=
  ⟨results_initial first,.suspendedStart b,⟨by nofun,.done⟩,.start aligned⟩

theorem run_projection (code : Code) (x : Int) (first : Ref) (basic : Basic commands)
    (ran : run {} commands (start (lower x .undef code) first) = some t) :
    Projected (.suspendedStart (code.body x .undef)) t ∧ Valid t :=
  (initial_projection (lower_aligned x .undef code) first).run
    (.begin (lower_closed x .undef code) first) basic ran

structure Prefix (root : Generators.State) (commands : List Command) (t : AsyncGenerators.State) : Prop where
  projection : Projected root t
  order : t.history.map (fun x => x.entry.request) ++ t.phase.queue.map Entry.request =
    requests commands
  fresh : t.refs.Nodup
  delivered : ∀ x ∈ t.history, x.Delivered t.world ∧ Visible t.world x
  pending : ∀ e ∈ t.phase.queue, t.world.promises e.pair.promise = some (.pending []) ∧
    t.world.cells e.pair.cell = some (e.pair.promise,false)
  drains : Drains t

theorem run_prefix (code : Code) (x : Int) (first : Ref) (basic : Basic commands)
    (ran : run {} commands (start (lower x .undef code) first) = some t) :
    Prefix (.suspendedStart (code.body x .undef)) commands t := by
  obtain ⟨proj,valid⟩ := run_projection code x first basic ran
  refine ⟨proj,run_order ran,run_distinct ran,?_,?_,valid.drains⟩
  · intro z mem
    exact ⟨run_delivered ran z mem,(proj.results.past z mem).2.1⟩
  · intro z mem
    have slot := valid.memory.slots z mem
    exact ⟨slot.pending,slot.unused⟩

theorem Projected.unique (a : Projected root s) (b : Projected root t)
    (same : s.history.map (fun x => x.entry.request) = t.history.map (fun x => x.entry.request)) :
    s.history.map Response.reply = t.history.map Response.reply := by
  obtain ⟨_,left,_⟩ := a.path
  obtain ⟨_,right,_⟩ := b.path
  have history := left.history
  rw [same] at history
  exact (history.unique right.history).1

theorem Projected.completed_unique {first second : List Command}
    (a : Projected root s) (b : Projected root t)
    (left : Completed first s) (right : Completed second t)
    (same : requests first = requests second) :
    s.history.map Response.reply = t.history.map Response.reply :=
  a.unique b (left.ordered.trans (same.trans right.ordered.symm))

end
end ECMA.AsyncGenerators.Projection
