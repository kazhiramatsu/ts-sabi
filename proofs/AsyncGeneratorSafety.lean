import AsyncGeneratorLaws
import PromiseLaws

/- Every response recorded by the generator has the corresponding
   settlement in the host's promise table. Later requests and jobs keep
   that settlement and its resolving functions locked. -/
namespace ECMA.AsyncGenerators
open Objects
open Generators (Reply IteratorResult Request)
open Promises (Host Outcome Appends Retains)

def Response.outcome (r : Response) : Outcome :=
  match r.reply with
  | .ok _ => .ok (.ref r.entry.resultRef)
  | .error reason => .error reason

def Response.Delivered (r : Response) (w : Promises.State) : Prop :=
  w.promises r.entry.pair.promise = some (.settled r.outcome) ∧
  w.cells r.entry.pair.cell = some (r.entry.pair.promise, true)

def Runtime.Safe (r : Runtime) : Prop := ∀ x ∈ r.history, x.Delivered r.world

variable {host : Host} {before after : Promises.State} {entry : Entry} {reply : Reply}
  {s t : State} {req : Request} {p : Ref} {out : Outcome} {tag : Nat}

theorem Response.Delivered.persists {x : Response} (valid : x.Delivered before)
    (kept : Retains before after) : x.Delivered after :=
  ⟨kept.1 _ _ valid.1, kept.2 _ _ valid.2⟩

private theorem settled {v : Outcome} (h : Promises.settle p v before = some after) :
    after.promises p = some (.settled v) := by
  unfold Promises.settle at h
  split at h
  · cases h
    exact Promises.State.putStatus_here _ _ _
  · contradiction

theorem iteratorObject_getThen (hooks : Hooks) (fuel : Nat) (w : Heap) (x : Ref) (r : IteratorResult) :
    ordinaryGet hooks (fuel+1) x Promises.thenKey (.ref x) (put w x (iteratorObject r)) =
      some ⟨put w x (iteratorObject r), .ok .undef, []⟩ := by
  have absent : (iteratorObject r).own Promises.thenKey = none := by rfl'
  rw [ordinaryGet]
  simp [Bind.bind, bindAction, current, absent]
  rfl

private theorem wrapper_settled {r : IteratorResult}
    (unused : before.cells entry.pair.cell = some (entry.pair.promise, false))
    (different : entry.resultRef ≠ entry.pair.promise)
    (fresh : before.promises entry.resultRef = none)
    (h : Promises.resolve host entry.pair (.ref entry.resultRef)
      {before with heap := put before.heap entry.resultRef (iteratorObject r)} = some after) :
    after.promises entry.pair.promise = some (.fulfilled (.ref entry.resultRef)) := by
  rw [Promises.resolve, Promises.claim_open
    (s := {before with heap := put before.heap entry.resultRef (iteratorObject r)}) _ unused] at h
  unfold Promises.resolveValue at h
  simp only [different, ↓reduceIte, Promises.State.mark, fresh, Option.isSome_none,
    Bool.false_eq_true, Promises.State.record] at h
  cases fuel : host.fuel with
  | zero => simp [fuel, ordinaryGet, unsupported] at h
  | succ n =>
    rw [fuel, iteratorObject_getThen] at h
    exact settled (v := .ok (.ref entry.resultRef)) h

theorem complete_safe (h : complete host entry reply before = some after) :
    Appends before after ∧ (Response.mk entry reply).Delivered after := by
  obtain ⟨_, guard, h⟩ := Option.bind_eq_some_iff.mp h
  have unused : before.cells entry.pair.cell = some (entry.pair.promise, false) := by
    simpa [_root_.guard] using guard
  cases reply with
  | error e =>
    have progress := Promises.reject_progress (err := e) (pair := entry.pair) (s := before) h
    change Promises.reject entry.pair e before = some after at h
    rw [Promises.reject, Promises.claim_open _ unused] at h
    exact ⟨progress.1, settled h, progress.2⟩
  | ok r =>
    obtain ⟨_, guard, body⟩ := Option.bind_eq_some_iff.mp h
    have fresh : entry.resultRef ≠ entry.pair.promise ∧ before.promises entry.resultRef = none := by
      simpa [_root_.guard] using guard
    let world := {before with heap := put before.heap entry.resultRef (iteratorObject r)}
    have progress := Promises.resolve_progress (host := host) (pair := entry.pair)
      (s := world) (v := .ref entry.resultRef) body
    exact ⟨progress.1, wrapper_settled (host := host) (r := r) unused fresh.1 fresh.2 body,
      progress.2⟩

private theorem body_appends {b : Body} {boundary : Boundary}
    (ran : runBody b before = some (boundary, after)) : Appends before after := by
  induction b generalizing before with
  | finish | pause | wait => cases ran; exact .refl _
  | action op k ih =>
    rw [runBody] at ran
    obtain ⟨value, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    exact ih value.result (before := before.objects value) ran

private theorem advance_appends {work : Work} {boundary : Boundary}
    (ran : advance work before = some (boundary, after)) : Appends before after := by
  cases work with
  | body b => exact body_appends (b := b) ran
  | awaitReturn => cases ran; exact .refl _

variable {r a b : Runtime} {head : Entry} {tail : List Entry} {work : Work}

def Progress (a b : Runtime) : Prop :=
  Appends a.world b.world ∧ (a.Safe → b.Safe)

theorem Progress.trans (x : Progress r a) (y : Progress a b) : Progress r b :=
  ⟨x.1.trans y.1, fun ok => y.2 (x.2 ok)⟩

private theorem same_history (retained : Retains a.world b.world)
    (history : b.history = a.history) (safe : a.Safe) : b.Safe := by
  intro x hx
  rw [history] at hx
  exact (safe x hx).persists retained

private theorem same_progress (more : Appends a.world b.world) (history : b.history = a.history) :
    Progress a b := ⟨more, same_history more.1 history⟩

private theorem completed (more : Appends r.world before)
    (ran : complete host entry reply before = some after) :
    Progress r { r with world := after, history := r.history ++ [⟨entry, reply⟩] } := by
  obtain ⟨added, certified⟩ := complete_safe ran
  refine ⟨more.trans added, ?_⟩
  intro safe x hx
  rcases List.mem_append.mp hx with old | last
  · exact (safe x old).persists (more.trans added).1
  · cases List.mem_singleton.mp last
    exact certified

theorem drive_progress (ran : drive host head work r tail = some t) :
    Progress r t.toRuntime := by
  induction tail generalizing head work r
  case' cons e es ih => skip
  all_goals
    rw [drive] at ran
    obtain ⟨⟨boundary, world⟩, action, ran⟩ := Option.bind_eq_some_iff.mp ran
    have more := advance_appends action
  all_goals cases boundary with
  | awaiting value resume =>
    obtain ⟨⟨promise, new⟩, resolved, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, subscribed, ran⟩ := Option.bind_eq_some_iff.mp ran
    cases ran
    exact same_progress ((more.trans (Promises.promiseResolve_appends resolved)).trans
      (Promises.register_appends subscribed)) rfl
  | ready reply next =>
    obtain ⟨world, finished, ran⟩ := Option.bind_eq_some_iff.mp ran
    have recorded := completed (r := r) more finished
    first
    | cases ran; exact recorded
    | exact recorded.trans (ih (head := e) (work := next.resume e.request) ran)

theorem enqueue_progress {phase : Phase} (ran : enqueue host phase head r = some t) :
    Progress r t.toRuntime := by
  cases phase with
  | suspendedStart => exact drive_progress (work := initial _ _) ran
  | suspendedYield => exact drive_progress (work := unwrap _ _) ran
  | completed => exact drive_progress (work := drain _) ran
  | executing | awaitingReturn => cases ran; exact same_progress (.refl _) rfl

theorem send_progress (ran : send host req s = some (p,t)) : Progress s.toRuntime t.toRuntime := by
  obtain ⟨⟨pair, world⟩, created, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, enqueued, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  exact (same_progress (b := {s.toRuntime with world, nextRef := s.nextRef + 2})
    (Promises.create_appends created) rfl).trans (enqueue_progress enqueued)

theorem deliver_progress (ran : deliver host tag out s = some t) :
    Progress s.toRuntime t.toRuntime := by
  cases phase : s.phase <;> simp only [deliver, phase] at ran <;> try contradiction
  all_goals split at ran <;> first | contradiction | exact drive_progress ran

private theorem step_split (ran : step host s = some t) :
    ∃ world msg, Promises.step host s.world = some (world,msg) ∧
      Progress ({s.toRuntime with world}) t.toRuntime := by
  obtain ⟨⟨world,msg⟩,job,ran⟩ := Option.bind_eq_some_iff.mp ran
  refine ⟨world,msg,job,?_⟩
  cases msg with
  | none => cases ran; exact same_progress (.refl _) rfl
  | some pair =>
    obtain ⟨tag,out⟩ := pair
    exact deliver_progress (host := host) (s := {s with world}) (tag := tag) (out := out) ran

theorem step_jobs (ran : step host s = some t) :
    ∃ job rest more, s.world.jobs = job :: rest ∧ t.world.jobs = rest ++ more := by
  obtain ⟨world,_,job,progress⟩ := step_split ran
  obtain ⟨j, rest, old, _, appended, new⟩ := Promises.step_fifo job
  obtain ⟨added, final⟩ := progress.1.2
  change t.world.jobs = world.jobs ++ added at final
  exact ⟨j,rest,appended++added,old,by rw [final,new,List.append_assoc]⟩

theorem step_safe (ran : step host s = some t) (valid : s.toRuntime.Safe) : t.toRuntime.Safe := by
  obtain ⟨world,_,job,progress⟩ := step_split ran
  exact progress.2 (same_history (a := s.toRuntime) (b := {s.toRuntime with world})
    (Promises.step_retains job) rfl valid)

theorem run_safe {commands} (ran : run host commands s = some t)
    (safe : s.toRuntime.Safe) : t.toRuntime.Safe := by
  induction commands generalizing s with
  | nil => cases ran; exact safe
  | cons cmd cmds ih =>
    cases cmd with
    | request =>
      rw [run] at ran
      obtain ⟨⟨p,m⟩,sent,later⟩ := Option.bind_eq_some_iff.mp ran
      exact ih later ((send_progress sent).2 safe)
    | job =>
      rw [run] at ran
      obtain ⟨m,advanced,later⟩ := Option.bind_eq_some_iff.mp ran
      exact ih later (step_safe advanced safe)

theorem run_delivered {body : Body} {fresh : Ref} {world : Promises.State} {commands}
    (ran : run host commands (start body fresh world) = some t) :
    ∀ x ∈ t.history, x.Delivered t.world := run_safe ran (by intro x hx; cases hx)

end ECMA.AsyncGenerators
