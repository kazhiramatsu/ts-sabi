import AsyncGeneratorClosed

/- A finite sequence of primitive-valued calls needs only finitely
   many promise jobs. There is no numeric job bound in this proof.
   While the queue is nonempty the next host job resumes its head. -/
namespace ECMA.AsyncGenerators
open Objects
open Generators (Request Reply)
open Promises (Outcome)

namespace Closed

inductive Clean : Work → Prop where
  | body (closed : ClosedBody b) : Clean (.body b)
  | ret : Clean (.awaitReturn (.prim v))

inductive Idle : After → Prop where
  | done : Idle .completed
  | yield (live : ∀ i, BasicInput i → ClosedBody (k i)) : Idle (.yielded k)

inductive Live : Phase → List Promises.Job → Prop where
  | start (closed : ClosedBody b) : Live (.suspendedStart b) []
  | suspended (live : ∀ i, BasicInput i → ClosedBody (k i)) : Live (.suspendedYield k) []
  | executing (next : ClosedBody (k (.ok (.prim v)))) :
      Live (.executing tag k e tail) [.reaction (.resume tag) (.ok (.prim v))]
  | returning : Live (.awaitingReturn tag e tail) [.reaction (.resume tag) (.ok (.prim v))]
  | completed : Live .completed []

structure Valid (s : State) : Prop where
  memory : Memory s.toRuntime s.phase.queue
  live : Live s.phase s.world.jobs

def Drains (s : State) : Prop :=
  ∃ (n : Nat) (t : State), run {} (List.replicate n .job) s = some t ∧
    t.phase.queue = [] ∧ t.world.jobs = []

def Success (result : Option State) : Prop :=
  ∃ t, result = some t ∧ Valid t ∧ Drains t

variable {s t : State} {r : Runtime} {e : Entry} {q : List Entry} {w : Work}
    {req : Request} {after : After} {v : Primitive.Value} {k : Option (Outcome → Body)}

theorem Basic.drain (basic : BasicRequest req) : Clean (drain req) := by
  cases basic with
  | ret => exact .ret
  | next | raise => exact .body .finish

theorem Idle.resume (idle : Idle after) (basic : BasicRequest req) :
    Clean (after.resume req) := by
  cases idle with
  | done => exact Basic.drain basic
  | yield live =>
    cases basic with
    | next => exact .body (live _ .next)
    | ret => exact .body (.wait (live _ .ret))
    | raise => exact .body (live _ .raise)

theorem Drains.step (job : AsyncGenerators.step {} s = some t) (rest : Drains t) :
    Drains s := by
  obtain ⟨n, u, ran, empty⟩ := rest
  exact ⟨n+1, u, by rw [List.replicate_succ, run, job]; exact ran, empty⟩

def onward (r : Runtime) (after : After) : List Entry → Option State
  | [] => some ⟨r, after.idle⟩
  | e :: q => drive {} e (after.resume e.request) r q

private theorem drive_ready {reply : Reply}
    (hit : advance w r.world = some (.ready reply after, r.world)) (slot : Slot r e) :
    drive {} e w r q = onward (updated r e reply) after q := by
  rw [drive, hit]
  simp only [Option.bind_eq_bind, Option.bind_some, slot.complete_eq]
  cases q <;> rfl

def pending (tag : Nat) (e : Entry) (q : List Entry) : Option (Outcome → Body) → Phase
  | some f => .executing tag f e q
  | none => .awaitingReturn tag e q

def continuation (v : Primitive.Value) : Option (Outcome → Body) → Body
  | some f => f (.ok (.prim v))
  | none => .finish (.returned (.prim v))

private theorem resume_step {tag : Nat}
    (ready : r.world.jobs = [.reaction (.resume tag) (.ok (.prim v))]) :
    step {} ⟨r, pending tag e q k⟩ =
      drive {} e (.body (continuation v k)) (clearing r) q := by
  rw [step, Promises.step_resume {} ready]
  cases k <;> simp only [Option.bind_eq_bind, Option.bind_some, deliver, pending, ↓reduceIte] <;> rfl

private theorem drive_wait
    (hit : advance w r.world = some (.awaiting (.prim v) k, r.world))
    (good : Memory r (e :: q)) (empty : r.world.jobs = [])
    (closed : ClosedBody (continuation v k))
    (rest : Success (drive {} e (.body (continuation v k)) (clearing (notification r v)) q)) :
    Success (drive {} e w r q) := by
  obtain ⟨world, resolved, subscribed⟩ := good.schedule v
  let u := notification r v
  let phase := pending r.nextRef e q k
  have jobs : u.world.jobs = [.reaction (.resume r.nextRef) (.ok (.prim v))] := by
    change r.world.jobs ++ _ = _
    rw [empty, List.nil_append]
  obtain ⟨t, ran, _, drains⟩ := rest
  refine ⟨⟨u,phase⟩, ?_, ?_, Drains.step ((resume_step jobs).trans ran) drains⟩
  · rw [drive, hit]
    simp only [Option.bind_eq_bind, Option.bind_some, resolved, subscribed]
    cases k <;> rfl
  · constructor
    · cases k <;> exact good.notified v
    · change Live phase u.world.jobs
      rw [jobs]
      cases k with
      | none => exact .returning
      | some => exact .executing closed

def CanStart (q : List Entry) : Prop :=
  ∀ {r : Runtime} {after : After}, Memory r q → r.world.jobs = [] → Idle after →
    Success (onward r after q)

private theorem finish (start : CanStart q)
    (good : Memory r (e :: q)) (empty : r.world.jobs = []) (idle : Idle after)
    {reply : Reply} (hit : advance w r.world = some (.ready reply after, r.world)) :
    Success (drive {} e w r q) := by
  rw [drive_ready hit (good.slots e (.head _))]
  apply start (good.responded reply) _ idle
  cases reply <;> exact empty

theorem CanStart.drive (start : CanStart q) (good : Memory r (e :: q))
    (empty : r.world.jobs = []) (clean : Clean w) :
    Success (drive {} e w r q) := by
  cases clean with
  | ret =>
    apply drive_wait (k := none) rfl good empty .finish
    exact finish start (good.notified _).clear rfl .done rfl
  | body closed =>
    induction closed generalizing r with
    | finish => exact finish start good empty .done rfl
    | pause all => exact finish start good empty (.yield all) rfl
    | wait next ih =>
      exact drive_wait rfl good empty next (ih (good.notified _).clear rfl)

theorem canStart (q : List Entry) : CanStart q := by
  induction q with
  | nil =>
    intro r after good empty idle
    refine ⟨⟨r,after.idle⟩, rfl, ?_, 0, _, rfl, ?_, empty⟩
    · cases idle with
      | done => exact ⟨good, empty.symm ▸ Live.completed⟩
      | yield all => exact ⟨good, empty.symm ▸ Live.suspended all⟩
    · cases after <;> rfl
  | cons e q ih =>
    intro r after good empty idle
    exact ih.drive good empty (idle.resume (good.slots e (.head _)).basic)

theorem Valid.busy (valid : Valid s) (busy : s.world.jobs ≠ []) : Success (step {} s) := by
  obtain ⟨r,phase⟩ := s
  obtain ⟨good,live⟩ := valid
  change Memory r phase.queue at good
  change Live phase r.world.jobs at live
  change r.world.jobs ≠ [] at busy
  generalize jobs : r.world.jobs = items at live
  cases live with
  | start | suspended | completed => exact absurd jobs busy
  | @executing k tag e tail v next =>
    change Success (step {} ⟨r, pending tag e tail (some k)⟩)
    rw [resume_step (k := some k) (e := e) (q := tail) jobs]
    exact CanStart.drive (canStart tail) good.clear rfl (.body next)
  | @returning tag e tail v =>
    change Success (step {} ⟨r, pending tag e tail none⟩)
    rw [resume_step (k := none) (e := e) (q := tail) jobs]
    exact CanStart.drive (canStart tail) good.clear rfl (.body .finish)

theorem Valid.drains (valid : Valid s) : Drains s := by
  by_cases quiet : s.world.jobs = []
  · refine ⟨0, s, rfl, ?_, quiet⟩
    have live := valid.live
    rw [quiet] at live
    generalize s.phase = phase at live ⊢
    cases live <;> rfl
  · obtain ⟨t,job,_,rest⟩ := valid.busy quiet
    exact .step job rest

private theorem initial_clean {b : Body} (closed : ClosedBody b) (basic : BasicRequest req) :
    Clean (initial b req) := by
  cases basic with
  | next => exact .body closed
  | ret => exact .ret
  | raise => exact .body .finish

private theorem enqueue_total {phase : Phase}
    (good : Memory r (phase.queue ++ [e])) (live : Live phase r.world.jobs) :
    ∃ t, enqueue {} phase e r = some t ∧ Valid t := by
  generalize jobs : r.world.jobs = items at live
  cases live with
  | start closed =>
    have ok : Memory r [e] := good
    obtain ⟨t,ran,valid,_⟩ := CanStart.drive (canStart []) ok jobs
      (initial_clean closed (ok.slots e (.head _)).basic)
    exact ⟨t,ran,valid⟩
  | suspended all =>
    have ok : Memory r [e] := good
    obtain ⟨t,ran,valid,_⟩ := CanStart.drive (canStart []) ok jobs
      ((Idle.yield all).resume (ok.slots e (.head _)).basic)
    exact ⟨t,ran,valid⟩
  | completed =>
    have ok : Memory r [e] := good
    obtain ⟨t,ran,valid,_⟩ := CanStart.drive (canStart []) ok jobs
      (Basic.drain (ok.slots e (.head _)).basic)
    exact ⟨t,ran,valid⟩
  | executing next =>
    refine ⟨_, rfl, good, ?_⟩
    simp only [jobs]
    exact .executing next
  | returning =>
    refine ⟨_, rfl, good, ?_⟩
    simp only [jobs]
    exact .returning

theorem Valid.send_total (valid : Valid s) (basic : BasicRequest req) :
    ∃ t, send {} req s = some (s.nextRef,t) ∧ Valid t := by
  have good := valid.memory
  obtain ⟨t, enqueued, after⟩ := enqueue_total (phase := s.phase) (good.reserve basic) valid.live
  refine ⟨t, ?_, after⟩
  rw [send, good.create]
  simp only [Option.bind_eq_bind, Option.bind_some]
  change (do some (s.nextRef, ← enqueue {} s.phase (inserted s.toRuntime req)
    (reserved s.toRuntime))) = _
  rw [enqueued]
  rfl

theorem Valid.begin {body : Body} (closed : ClosedBody body) (first : Ref) :
    Valid (start body first) := ⟨initial_memory _, .start closed⟩

-- The host may check the queue when it is empty. Such a check stutters.
-- The witness below removes only these checks, yielding a schedule
-- whose every job actually executes on the original step function.
def play : List Command → State → Option State
  | [], s => some s
  | .request req :: more, s => do
    let (_, t) ← send {} req s
    play more t
  | .job :: more, s =>
    if s.world.jobs.isEmpty then play more s else step {} s >>= play more

def Basic (cmds : List Command) : Prop := ∀ req ∈ requests cmds, BasicRequest req

theorem Valid.play_total {cmds : List Command} (valid : Valid s) (basic : Basic cmds) :
    ∃ t, play cmds s = some t ∧ Valid t ∧
      ∃ actual, actual.Sublist cmds ∧ requests actual = requests cmds ∧ run {} actual s = some t := by
  induction cmds generalizing s with
  | nil => exact ⟨s, rfl, valid, [], .slnil, rfl, rfl⟩
  | cons cmd cmds ih =>
    cases cmd with
    | request req =>
      obtain ⟨mid,sent,next⟩ := valid.send_total (basic req (.head _))
      obtain ⟨t,ran,live,actual,sub,order,exec⟩ := ih next (fun q h => basic q (.tail _ h))
      refine ⟨t, ?_, live, .request req :: actual, .cons_cons _ sub, ?_, ?_⟩
      · rw [play, sent]; exact ran
      · simp [requests, order]
      · rw [run, sent]; exact exec
    | job =>
      by_cases empty : s.world.jobs = []
      · obtain ⟨t,ran,live,actual,sub,order,exec⟩ := ih valid basic
        exact ⟨t, by simp [play, empty, ran], live, actual, .cons _ sub, order, exec⟩
      · obtain ⟨mid,job,next,_⟩ := valid.busy empty
        obtain ⟨t,ran,live,actual,sub,order,exec⟩ := ih next basic
        refine ⟨t, ?_, live, .job :: actual, .cons_cons _ sub, order, ?_⟩
        · simp [play, empty, job, ran]
        · rw [run, job]; exact exec

private theorem run_append {a b : List Command} {u : State}
    (first : run {} a s = some t) (last : run {} b t = some u) :
    run {} (a ++ b) s = some u := by
  induction a generalizing s with
  | nil => cases first; exact last
  | cons cmd more ih =>
    cases cmd with
    | request req =>
      rw [run] at first
      obtain ⟨⟨_,_⟩,hit,first⟩ := Option.bind_eq_some_iff.mp first
      rw [List.cons_append, run, hit]
      exact ih first
    | job =>
      rw [run] at first
      obtain ⟨_,hit,first⟩ := Option.bind_eq_some_iff.mp first
      rw [List.cons_append, run, hit]
      exact ih first

theorem requests_append_jobs (cmds : List Command) (n : Nat) :
    requests (cmds ++ List.replicate n .job) = requests cmds := by
  induction cmds with
  | nil =>
    rw [List.nil_append]
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ]; exact ih
  | cons c rest ih => cases c <;> simp [requests, ih]

structure Completed (cmds : List Command) (t : State) : Prop where
  empty : t.phase.queue = []
  quiet : t.world.jobs = []
  ordered : t.history.map (fun x => x.entry.request) = requests cmds
  count : t.history.length = (requests cmds).length
  distinct : t.refs.Nodup
  settled : ∀ x ∈ t.history, x.Delivered t.world

structure Schedule (s : State) (cmds actual : List Command) (n : Nat) (t : State) : Prop where
  sub : actual.Sublist cmds
  same : requests actual = requests cmds
  checked : ∃ mid, play cmds s = some mid ∧ run {} actual s = some mid ∧
    run {} (List.replicate n .job) mid = some t
  whole : run {} (actual ++ List.replicate n .job) s = some t

-- Each actual call is kept in position. Only empty queue checks may be
-- skipped. Once the caller stops, finitely many jobs settle every reply.
theorem total {body : Body} {cmds : List Command} (closed : ClosedBody body)
    (first : Ref) (basic : Basic cmds) :
    ∃ actual n t, Schedule (start body first) cmds actual n t ∧ Completed cmds t := by
  obtain ⟨mid,checked,live,actual,sub,same,ran⟩ := (Valid.begin closed first).play_total basic
  obtain ⟨n,t,drained,empty,quiet⟩ := live.drains
  have whole := run_append ran drained
  have order := run_order whole
  rw [empty, List.map_nil, List.append_nil, requests_append_jobs, same] at order
  exact ⟨actual, n, t, ⟨sub, same, ⟨mid,checked,ran,drained⟩, whole⟩,
    empty, quiet, order, by simpa using congrArg List.length order,
    run_distinct whole, run_delivered whole⟩

end Closed
end ECMA.AsyncGenerators
