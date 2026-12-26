import AsyncFunction

namespace ECMA.AsyncFunctions
open Objects

-- A synchronous segment may append work and reserve names. It does not
-- consume previous jobs, settlements or suspended invocations.
structure Extends (s t : State) : Prop where
  world : Promises.Appends s.world t.world
  fresh : s.fresh ≤ t.fresh
  tags : s.nextTag ≤ t.nextTag
  old : ∀ tag, tag < s.nextTag → t.suspended tag = s.suspended tag

def Gone (s : State) (tag : Nat) := tag < s.nextTag ∧ s.suspended tag = none

section
variable {host : Promises.Host} {pair : Promises.Resolver} {s t u : State}
  {body : Body} {p : Ref} {tag n : Nat} {out : Promises.Outcome} {frame : Suspension}
  {msg reply : Option Promises.Resume}

theorem Extends.refl (s : State) : Extends s s :=
  ⟨.refl _, .refl, .refl, fun _ _ => rfl⟩

theorem Extends.trans (first : Extends s t) (last : Extends t u) : Extends s u :=
  ⟨first.world.trans last.world, Nat.le_trans first.fresh last.fresh,
    Nat.le_trans first.tags last.tags, fun i lt =>
      (last.old i (Nat.lt_of_lt_of_le lt first.tags)).trans (first.old i lt)⟩

theorem Extends.gone (ran : Extends s t) (old : Gone s tag) : Gone t tag :=
  ⟨Nat.lt_of_lt_of_le old.1 ran.tags, (ran.old tag old.1).trans old.2⟩

theorem allocate_extends (made : allocate s = some (pair, t)) : Extends s t := by
  obtain ⟨⟨_, _⟩, created, same⟩ := Option.bind_eq_some_iff.mp made
  cases same
  exact ⟨Promises.create_appends created, Nat.le_succ _, .refl, fun _ _ => rfl⟩

theorem suspend_extends {v : Val} (waiting : suspend host frame v s = some t) :
    Extends s t ∧ t.nextTag = s.nextTag + 1 ∧ t.suspended s.nextTag = some frame := by
  unfold suspend at waiting
  obtain ⟨_, _, waiting⟩ := Option.bind_eq_some_iff.mp waiting
  obtain ⟨⟨_, _⟩, resolved, waiting⟩ := Option.bind_eq_some_iff.mp waiting
  obtain ⟨_, attached, same⟩ := Option.bind_eq_some_iff.mp waiting
  cases same
  refine ⟨⟨(Promises.promiseResolve_appends resolved).trans (Promises.register_appends attached),
    Nat.le_succ _, Nat.le_succ _, ?_⟩, rfl, by simp [State.save]⟩
  intro i lt
  simp [State.save, Nat.ne_of_lt lt]

-- No invocation of the continuation occurs in this transition. Even
-- awaiting a primitive or an already fulfilled promise uses a job.
theorem await_suspends {v : Val} {k : Promises.Outcome → Body}
    (ran : runSegment host pair (.wait v k) s = some t) :
    t.nextTag = s.nextTag + 1 ∧ t.suspended s.nextTag = some ⟨pair, k⟩ :=
  (suspend_extends ran).2

theorem segment_extends (ran : runSegment host pair body s = some t) : Extends s t := by
  induction body generalizing pair s t with
  | finish exit =>
    rw [runSegment] at ran
    obtain ⟨_, done, same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    exact ⟨(Promises.forward_progress done).1, .refl, .refl, fun _ _ => rfl⟩
  | wait => exact (suspend_extends ran).1
  | effect op next ih =>
    rw [runSegment] at ran
    obtain ⟨result, _, continued⟩ := Option.bind_eq_some_iff.mp ran
    have later := ih result.result continued
    exact ⟨later.world, later.fresh, later.tags, later.old⟩
  | spawn child next childIH nextIH =>
    rw [runSegment] at ran
    obtain ⟨⟨childPair, _⟩, created, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, childDone, parent⟩ := Option.bind_eq_some_iff.mp ran
    exact (allocate_extends created).trans
      ((childIH childDone).trans (nextIH (.ref childPair.promise) parent))

theorem start_extends (ran : start host body s = some (p, t)) : Extends s t := by
  obtain ⟨⟨_, _⟩, made, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, segment, same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  exact (allocate_extends made).trans (segment_extends segment)

theorem spawn_order {child : Body} {next : Val → Body} {childPair : Promises.Resolver}
    (entry : allocate s = some (childPair, t))
    (childRan : runSegment host childPair child t = some u) :
    runSegment host pair (.spawn child next) s =
      runSegment host pair (next (.ref childPair.promise)) u := by
  simp [runSegment, entry, childRan]

theorem effect_order {op : Action Val} {next : Promises.Outcome → Body} {result : Finish Val}
    (acted : op s.world.heap = some result) :
    runSegment host pair (.effect op next) s =
      runSegment host pair (next result.result) {s with world := s.world.objects result} := by
  simp [runSegment, acted]

theorem effect_throws {op : Action Val} {next : Val → Body} {heap : Heap}
    {err : Abrupt} {events : List Objects.Event}
    (acted : op s.world.heap = some ⟨heap, .error err, events⟩) :
    runSegment host pair (.perform op next) s =
      runSegment host pair (.raise err)
        {s with world := s.world.objects (α := Val) ⟨heap, .error err, events⟩} :=
  effect_order acted

theorem resume_waiting (valid : tag < s.nextTag) (saved : s.suspended tag = some frame) :
    deliver host tag out s = runSegment host frame.pair (frame.next out) (s.clear tag) := by
  simp [deliver, valid, saved, _root_.guard]

theorem resume_rejection {next : Val → Body} {err : Abrupt}
    (valid : tag < s.nextTag) (saved : s.suspended tag = some ⟨pair, Body.continueWith next⟩) :
    deliver host tag (.error err) s = runSegment host pair (.raise err) (s.clear tag) :=
  resume_waiting valid saved

theorem resume_catch (v : Val) (next : Val → Body) (handler : Abrupt → Body) :
    (Body.awaiting v next).tryCatch handler =
      .wait v (fun result => match result with
        | .ok value => (next value).tryCatch handler
        | .error reason => handler reason) := by
  simp only [Body.awaiting, Body.tryCatch, Body.bindExit]
  congr 1
  funext result
  cases result <;> rfl

theorem finally_suspends (saved : Generators.Exit) (v : Val) (next : Promises.Outcome → Body) :
    (Body.finish saved).tryFinally (.wait v next) =
      .wait v (fun result => (next result).bindExit (Body.restore saved)) := by rfl

theorem finally_normal (saved : Generators.Exit) :
    (Body.finish saved).tryFinally .done = .finish saved := by rfl

theorem finally_throws (saved : Generators.Exit) (err : Abrupt) :
    (Body.finish saved).tryFinally (.raise err) = .raise err := by rfl

theorem deliver_progress (ran : deliver host tag out s = some t) :
    Promises.Appends s.world t.world ∧ Gone t tag ∧ (∀ i, Gone s i → Gone t i) := by
  by_cases valid : tag < s.nextTag
  · cases saved : s.suspended tag with
    | none => simp [deliver, valid, saved, _root_.guard] at ran
    | some frame =>
      rw [resume_waiting valid saved] at ran
      have later := segment_extends ran
      refine ⟨later.world, later.gone ⟨valid, by simp [State.clear]⟩, ?_⟩
      intro i gone
      exact later.gone ⟨gone.1, by simp [State.clear, gone.2]⟩
  · simp [deliver, valid, _root_.guard] at ran
    cases ran

theorem route_progress (ran : route host s msg = some (t, reply)) :
    Promises.Appends s.world t.world ∧ (∀ i, Gone s i → Gone t i) := by
  cases msg with
  | none => cases ran; exact ⟨.refl _, fun _ h => h⟩
  | some value =>
    obtain ⟨tag, result⟩ := value
    simp only [route] at ran
    split at ran
    · obtain ⟨_, delivered, same⟩ := Option.bind_eq_some_iff.mp ran
      cases same
      exact ⟨(deliver_progress delivered).1, (deliver_progress delivered).2.2⟩
    · cases ran; exact ⟨.refl _, fun _ h => h⟩

theorem step_trace (ran : step host s = some (t, reply)) :
    ∃ job, Promises.QueueTrace host s.world [job] t.world := by
  obtain ⟨⟨_, _⟩, stepped, routed⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨job, _, head, _⟩ := Promises.step_fifo stepped
  exact ⟨job, .turn head stepped (.sync (route_progress routed).1 (.stop _))⟩

theorem step_gone (ran : step host s = some (t, reply)) (gone : Gone s tag) : Gone t tag := by
  obtain ⟨⟨_, _⟩, _, routed⟩ := Option.bind_eq_some_iff.mp ran
  exact (route_progress routed).2 tag gone

theorem advance_gone (ran : advance host n s = some t) (gone : Gone s tag) : Gone t tag := by
  induction n generalizing s with
  | zero => cases ran; exact gone
  | succ n ih =>
    rw [advance] at ran
    obtain ⟨⟨_, received⟩, stepped, ran⟩ := Option.bind_eq_some_iff.mp ran
    cases received with
    | none => exact ih ran (step_gone stepped gone)
    | some => cases ran

theorem resume_once (ran : deliver host tag out s = some t) (later : advance host n t = some u)
    (again : Promises.Outcome) : deliver host tag again u = none := by
  obtain ⟨valid, missing⟩ := advance_gone later (deliver_progress ran).2.1
  simp [deliver, valid, missing, _root_.guard]

theorem advance_trace (ran : advance host n s = some t) :
    ∃ seen, seen.length = n ∧ Promises.QueueTrace host s.world seen t.world := by
  induction n generalizing s with
  | zero => cases ran; exact ⟨[], rfl, .stop _⟩
  | succ n ih =>
    rw [advance] at ran
    obtain ⟨⟨_, received⟩, stepped, ran⟩ := Option.bind_eq_some_iff.mp ran
    cases received with
    | none =>
      obtain ⟨job, first⟩ := step_trace stepped
      obtain ⟨seen, length, later⟩ := ih ran
      exact ⟨job :: seen, by simp [length], first.append later⟩
    | some => cases ran

theorem run_trace (ran : run host body n s = some (p, t)) :
    ∃ seen, seen.length = n ∧ Promises.QueueTrace host s.world seen t.world := by
  obtain ⟨⟨_, _⟩, began, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, advanced, same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  obtain ⟨seen, length, later⟩ := advance_trace advanced
  exact ⟨seen, length, .sync (start_extends began).world later⟩

theorem run_fifo (ran : run host body n s = some (p, t)) (enough : s.world.jobs.length ≤ n) :
    ∃ seen, Promises.QueueTrace host s.world seen t.world ∧
      seen.take s.world.jobs.length = s.world.jobs := by
  obtain ⟨seen, length, trace⟩ := run_trace ran
  exact ⟨seen, trace, trace.dispatched (length.symm ▸ enough)⟩

theorem trace_retains {world later : Promises.State} {seen : List Promises.Job}
    (trace : Promises.QueueTrace host world seen later) : Promises.Retains world later := by
  induction trace with
  | stop => exact (Promises.Appends.refl _).1
  | sync change _ ih => exact change.1.trans ih
  | turn _ step _ ih => exact (Promises.step_retains step).trans ih

theorem run_retains (ran : run host body n s = some (p, t)) :
    Promises.Retains s.world t.world := by
  obtain ⟨_, _, trace⟩ := run_trace ran
  exact trace_retains trace
end

-- A source proof can supply one constructor per primitive await and
-- reason about the continuation at the actual resumed value. The
-- number of awaits, arguments and branch choices are unrestricted.
inductive PureRun : Body → Nat → Promises.Outcome → Prop where
  | normal : PureRun (.finish .normal) 0 (.ok .undef)
  | returned (v : Primitive.Value) : PureRun (.finish (.returned (.prim v))) 0 (.ok (.prim v))
  | raised (e : Abrupt) : PureRun (.finish (.raised e)) 0 (.error e)
  | wait (v : Primitive.Value) (next : Promises.Outcome → Body)
      (rest : PureRun (next (.ok (.prim v))) n out) :
      PureRun (.wait (.prim v) next) (n+1) out

theorem PureRun.awaiting {v : Primitive.Value} {next : Val → Body} {n : Nat}
    {out : Promises.Outcome} (rest : PureRun (next (.prim v)) n out) :
    PureRun (.awaiting (.prim v) next) (n+1) out :=
  .wait v (Body.continueWith next) rest

-- The target is the only live async invocation, with no observers or
-- unrelated jobs. Previously settled wrapper promises may remain live.
structure Ready (pair : Promises.Resolver) (s : State) : Prop where
  pending : s.world.promises pair.promise = some (.pending [])
  unused : s.world.cells pair.cell = some (pair.promise, false)
  before : pair.promise < s.fresh
  earlier : pair.cell < s.world.next
  refs : ∀ p, s.fresh ≤ p → s.world.promises p = none
  cells : ∀ k, s.world.next ≤ k → s.world.cells k = none
  tags : ∀ i, s.nextTag ≤ i → s.suspended i = none
  idle : s.world.jobs = []

private def initial : State :=
  { world := {
      promises := fun p => if p = 1 then some (.pending []) else none
      cells := fun k => if k = 0 then some (1, false) else none
      next := 1 }
    fresh := 2 }

private theorem allocated : allocate {} = some (⟨1, 0⟩, initial) := by rfl'

private theorem initial_ready : Ready ⟨1, 0⟩ initial := by
  refine ⟨rfl, rfl, by decide, by decide, ?_, ?_, fun _ _ => rfl, rfl⟩
  · intro p lt
    have ne : p ≠ 1 := Nat.ne_of_gt lt
    simp [initial, ne]
  · intro k lt
    have ne : k ≠ 0 := Nat.ne_of_gt lt
    simp [initial, ne]

def primitiveWorld (s : State) (v : Primitive.Value) : Promises.State :=
  let pair : Promises.Resolver := ⟨s.fresh, s.world.next⟩
  let fresh := (s.world.putStatus s.fresh (.pending [])).mark pair false
  let entered := {fresh with next := s.world.next + 1}
  let settled := (entered.mark pair true).putStatus s.fresh (.fulfilled (.prim v))
  {(settled.record (.settle s.fresh (.ok (.prim v)))) with jobs := []}

def paused (s : State) (v : Primitive.Value) (frame : Suspension) : State :=
  s.save frame {primitiveWorld s v with jobs := [.reaction (.resume s.nextTag) (.ok (.prim v))]}

private def resumed (s : State) (v : Primitive.Value) (frame : Suspension) : State :=
  (s.save frame (primitiveWorld s v)).clear s.nextTag

section
variable {s t : State} {pair : Promises.Resolver} {host : Promises.Host}

theorem primitive_resolution (host : Promises.Host) (v : Primitive.Value)
    (ready : Ready pair s) :
    Promises.promiseResolve host s.fresh (.prim v) s.world = some (s.fresh, primitiveWorld s v) := by
  have ref := ready.refs s.fresh .refl
  have cell := ready.cells s.world.next .refl
  simp [Promises.promiseResolve, Promises.create, Promises.issue, Promises.resolve,
    Promises.claim, Promises.resolveValue, Promises.settle, Promises.State.putStatus,
    Promises.State.mark, Promises.State.record, Promises.Status.settled, primitiveWorld,
    _root_.guard, ref, cell, ready.idle]

theorem wait_primitive (host : Promises.Host) (v : Primitive.Value)
    (next : Promises.Outcome → Body) (ready : Ready pair s) :
    runSegment host pair (.wait (.prim v) next) s = some (paused s v ⟨pair, next⟩) := by
  have vacant := ready.tags s.nextTag .refl
  have settled : (primitiveWorld s v).promises s.fresh =
      some (.settled (.ok (.prim v))) := by
    simp [primitiveWorld, Promises.State.record, Promises.Status.settled]
  simp [runSegment, suspend, _root_.guard, vacant, primitive_resolution host v ready,
    Promises.subscribe_settled _ settled, paused]
  rfl

private theorem resumed_ready (v : Primitive.Value) (frame : Suspension) (ready : Ready pair s) :
    Ready pair (resumed s v frame) := by
  refine ⟨?_, ?_, Nat.lt_succ_of_lt ready.before, Nat.lt_succ_of_lt ready.earlier, ?_, ?_, ?_, rfl⟩
  · simp [resumed, State.clear, State.save, primitiveWorld, Promises.State.record,
      Promises.State.putStatus, Promises.State.mark, Nat.ne_of_lt ready.before, ready.pending]
  · simp [resumed, State.clear, State.save, primitiveWorld, Promises.State.record,
      Promises.State.putStatus, Promises.State.mark, Nat.ne_of_lt ready.earlier, ready.unused]
  · intro p h
    change s.fresh + 1 ≤ p at h
    simp [resumed, State.clear, State.save, primitiveWorld, Promises.State.record,
      Promises.State.putStatus, Promises.State.mark, Nat.ne_of_gt h, ready.refs p (Nat.le_of_lt h)]
  · intro k h
    change s.world.next + 1 ≤ k at h
    simp [resumed, State.clear, State.save, primitiveWorld, Promises.State.record,
      Promises.State.putStatus, Promises.State.mark, Nat.ne_of_gt h, ready.cells k (Nat.le_of_lt h)]
  · intro i h
    change s.nextTag + 1 ≤ i at h
    simp [resumed, State.clear, State.save, Nat.ne_of_gt h, ready.tags i (Nat.le_of_lt h)]

private theorem resume_primitive {v : Primitive.Value} {next : Promises.Outcome → Body}
    (entered : runSegment host pair (next (.ok (.prim v))) (resumed s v ⟨pair, next⟩) = some t) :
    step host (paused s v ⟨pair, next⟩) = some (t, none) := by
  simp [step, paused, Promises.step, Promises.dispatch, route, deliver, State.save, State.clear,
    _root_.guard]
  exact Option.bind_eq_some_iff.mpr ⟨t, entered, rfl⟩

private theorem finish_ready (host : Promises.Host) (exit : Generators.Exit)
    (ready : Ready pair s)
    (direct : Promises.forward host pair (exitOutcome exit) s.world =
      Promises.settle pair.promise (exitOutcome exit) (s.world.mark pair true)) :
    ∃ t, (runSegment host pair (.finish exit) s >>= advance host 0) = some t ∧
      t.world.promises pair.promise = some (.settled (exitOutcome exit)) ∧ t.world.jobs = [] := by
  have pending : (s.world.mark pair true).promises pair.promise = some (.pending []) :=
    ready.pending
  rw [runSegment, direct, Promises.settle_fifo _ pending]
  simp [advance, Promises.State.record, ready.idle, Promises.State.mark]

private theorem pure_reaches (host : Promises.Host) {body : Body} {n : Nat} {out : Promises.Outcome}
    (ready : Ready pair s) (path : PureRun body n out) :
    ∃ t, (runSegment host pair body s >>= advance host n) = some t ∧
      t.world.promises pair.promise = some (.settled out) ∧ t.world.jobs = [] := by
  induction path generalizing s with
  | normal =>
    apply finish_ready host .normal ready
    exact Promises.claim_open _ ready.unused
  | returned v =>
    apply finish_ready host (.returned (.prim v)) ready
    exact Promises.claim_open _ ready.unused
  | raised e =>
    apply finish_ready host (.raised e) ready
    exact Promises.claim_open _ ready.unused
  | wait v next _ ih =>
    obtain ⟨last, done, settled, idle⟩ := ih (resumed_ready v ⟨pair, next⟩ ready)
    obtain ⟨entered, first, later⟩ := Option.bind_eq_some_iff.mp done
    exact ⟨last, by simp [wait_primitive host v next ready, advance, resume_primitive first, later],
      settled, idle⟩

theorem pure_run (host : Promises.Host) {body : Body} {n : Nat} {out : Promises.Outcome}
    (path : PureRun body n out) :
    ∃ t, run host body n {} = some (1, t) ∧
      t.world.promises 1 = some (.settled out) ∧ t.world.jobs = [] := by
  obtain ⟨t, done, settled, idle⟩ := pure_reaches host initial_ready path
  obtain ⟨entered, first, later⟩ := Option.bind_eq_some_iff.mp done
  exact ⟨t, by simp [run, start, allocated, first, later], settled, idle⟩

end
end ECMA.AsyncFunctions
