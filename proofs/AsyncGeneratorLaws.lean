import AsyncGenerator

/- A successful transition can only retire a prefix of outstanding
   requests. It can never respond to a later request first, even on
   rejection or when a single job drains several queued requests. -/
namespace ECMA.AsyncGenerators
open Objects
open Generators (Request Reply)
open Promises (Host Outcome)

def FIFO (history : List Response) (pending : List Entry) (t : State) : Prop :=
  ∃ new, t.history = history ++ new ∧ new.map Response.entry ++ t.phase.queue = pending

variable {host : Host} {head : Entry} {tail : List Entry} {r : Runtime} {work : Work}
  {s t u : State} {req : Request} {p : Ref} {tag : Nat} {out : Outcome}
  {history : List Response} {pending : List Entry}

theorem FIFO.first (ok : FIFO history (head :: tail) t) :
    (t.history = history ∧ t.phase.queue = head :: tail) ∨
      ∃ reply more, t.history = history ++ ⟨head, reply⟩ :: more ∧
        more.map Response.entry ++ t.phase.queue = tail := by
  obtain ⟨new, h, q⟩ := ok
  cases new with
  | nil => exact .inl ⟨by simpa using h, q⟩
  | cons answer more =>
    obtain ⟨e, reply⟩ := answer
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at q
    exact .inr ⟨reply, more, by simpa only [q.1] using h, q.2⟩

theorem FIFO.count (ok : FIFO history pending t) :
    t.history.length + t.phase.queue.length = history.length + pending.length := by
  obtain ⟨new, h, rfl⟩ := ok
  simp only [h, List.length_append, List.length_map, Nat.add_assoc]

theorem FIFO.trans (a : FIFO history pending s) (b : FIFO s.history s.phase.queue t) :
    FIFO history pending t := by
  obtain ⟨xs, h, q⟩ := a
  obtain ⟨ys, later, rest⟩ := b
  exact ⟨xs ++ ys, by rw [later, h, List.append_assoc],
    by rw [List.map_append, List.append_assoc, rest, q]⟩

private theorem FIFO.head_done {reply : Reply}
    (later : FIFO (history ++ [⟨head, reply⟩]) tail t) : FIFO history (head :: tail) t := by
  obtain ⟨new, h, q⟩ := later
  exact ⟨⟨head, reply⟩ :: new, by simpa using h, by simp [q]⟩

private theorem keep (s : State) : FIFO s.history s.phase.queue s :=
  ⟨[], by simp, rfl⟩

theorem drive_fifo (ran : drive host head work r tail = some t) :
    FIFO r.history (head :: tail) t := by
  induction tail generalizing head work r
  case' cons e es ih => skip
  all_goals
    rw [drive] at ran
    obtain ⟨⟨boundary, world⟩, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  all_goals cases boundary with
  | awaiting value resume =>
    obtain ⟨⟨_, _⟩, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    cases resume <;> cases ran <;> exact ⟨[], by simp, rfl⟩
  | ready reply next =>
    obtain ⟨world, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    apply FIFO.head_done (reply := reply)
    first
    | cases next <;> cases ran <;> exact ⟨[], by simp, rfl⟩
    | exact ih (head := e) (work := next.resume e.request)
        (r := {r with world, history := r.history ++ [⟨head, reply⟩]}) ran

theorem enqueue_fifo {phase : Phase} (ran : enqueue host phase head r = some t) :
    FIFO r.history (phase.queue ++ [head]) t := by
  cases phase with
  | suspendedStart => exact drive_fifo (work := initial _ _) ran
  | suspendedYield => exact drive_fifo (work := unwrap _ _) ran
  | completed => exact drive_fifo (work := drain _) ran
  | executing | awaitingReturn => cases ran; exact ⟨[], by simp, rfl⟩

private theorem create_name {before after : Promises.State} {pair : Promises.Resolver}
    (h : Promises.create p before = some (pair, after)) : pair.promise = p := by
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rfl

theorem send_fifo (ran : send host req s = some (p,t)) :
    p = s.nextRef ∧ ∃ entry, entry.request = req ∧ entry.pair.promise = p ∧
      FIFO s.history (s.phase.queue ++ [entry]) t := by
  obtain ⟨⟨pair, world⟩, created, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, enqueued, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  exact ⟨rfl, ⟨req, pair, s.nextRef + 1⟩, rfl, create_name created,
    enqueue_fifo (r := {s.toRuntime with world, nextRef := s.nextRef + 2}) enqueued⟩

theorem deliver_fifo (ran : deliver host tag out s = some t) :
    s.phase.tag = some tag ∧ FIFO s.history s.phase.queue t := by
  cases phase : s.phase <;> simp only [deliver, phase] at ran <;> try contradiction
  all_goals split at ran
  all_goals first | contradiction | subst tag; exact ⟨rfl, drive_fifo ran⟩

theorem step_fifo (ran : step host s = some t) :
    FIFO s.history s.phase.queue t := by
  obtain ⟨⟨world, msg⟩, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases msg with
  | none => cases ran; exact keep _
  | some message =>
    obtain ⟨tag, out⟩ := message
    exact (deliver_fifo (s := {s with world}) (tag := tag) (out := out) ran).2

-- Arbitrary finite interleavings of calls and host jobs. A step may
-- legitimately leave requests outstanding, for instance on a pending
-- thenable. The order theorem makes no eventual-settlement assumption.
inductive Command where
  | request (req : Request)
  | job

def requests : List Command → List Request
  | [] => []
  | .request req :: more => req :: requests more
  | .job :: more => requests more

def run (host : Host) : List Command → State → Option State
  | [], s => some s
  | .request req :: more, s => do
    let (_, t) ← send host req s
    run host more t
  | .job :: more, s => step host s >>= run host more

theorem FIFO.extend {more : List Entry}
    (a : FIFO history pending s) (b : FIFO s.history (s.phase.queue ++ more) t) :
    FIFO history (pending ++ more) t := by
  obtain ⟨xs, h, q⟩ := a
  obtain ⟨ys, later, rest⟩ := b
  refine ⟨xs ++ ys, by rw [later, h, List.append_assoc], ?_⟩
  rw [List.map_append, List.append_assoc, rest, ← List.append_assoc, q]

theorem run_fifo {commands : List Command} (ran : run host commands s = some t) :
    ∃ entries, entries.map Entry.request = requests commands ∧
      FIFO s.history (s.phase.queue ++ entries) t := by
  induction commands generalizing s with
  | nil =>
    cases ran
    exact ⟨[], rfl, by simpa using keep t⟩
  | cons cmd commands ih =>
    cases cmd with
    | request req =>
      rw [run] at ran
      obtain ⟨⟨p, mid⟩, sent, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨_, entry, request, _, progress⟩ := send_fifo sent
      obtain ⟨entries, order, later⟩ := ih ran
      exact ⟨entry :: entries, by simp [requests, request, order],
        by simpa using progress.extend later⟩
    | job =>
      rw [run] at ran
      obtain ⟨mid, step, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨entries, order, later⟩ := ih ran
      exact ⟨entries, order, (step_fifo step).extend later⟩

theorem run_order {body : Body} {fresh : Ref} {world : Promises.State}
    {commands : List Command} (ran : run host commands (start body fresh world) = some t) :
    t.history.map (fun x => x.entry.request) ++ t.phase.queue.map Entry.request =
      requests commands := by
  obtain ⟨entries, order, new, hist, queue⟩ := run_fifo ran
  change t.history = [] ++ new at hist
  change new.map Response.entry ++ t.phase.queue = [] ++ entries at queue
  rw [List.nil_append] at hist queue
  rw [hist, ← order, ← queue, List.map_append, List.map_map]
  rfl

theorem run_completed {body : Body} {fresh : Ref} {world : Promises.State}
    {commands : List Command} (ran : run host commands (start body fresh world) = some t)
    (done : t.phase = .completed) :
    t.history.map (fun x => x.entry.request) = requests commands := by
  simpa [done, Phase.queue] using run_order ran

-- The reference supply also serves as a local source of resume tags.
-- Every new await gets a larger tag than the preceding await, and each
-- request receives its own promise even if the request values coincide.
def State.refs (s : State) : List Ref :=
  (s.history.map Response.entry ++ s.phase.queue).map fun e => e.pair.promise

structure State.Fresh (s : State) : Prop where
  ordered : s.refs.Pairwise (· < ·)
  bound : ∀ p ∈ s.refs, p < s.nextRef
  tagBound : ∀ tag, s.phase.tag = some tag → tag < s.nextRef

theorem FIFO.refs (ok : FIFO history pending t) :
    t.refs = (history.map Response.entry ++ pending).map fun e => e.pair.promise := by
  obtain ⟨new, h, rfl⟩ := ok
  simp only [State.refs, h, List.map_append, List.append_assoc]

private def Advances (base : Ref) (t : State) : Prop :=
  base ≤ t.nextRef ∧ ∀ tag, t.phase.tag = some tag → base ≤ tag ∧ tag < t.nextRef

private theorem drive_advances (ran : drive host head work r tail = some t) :
    Advances r.nextRef t := by
  induction tail generalizing head work r
  case' cons e es ih => skip
  all_goals
    rw [drive] at ran
    obtain ⟨⟨boundary, world⟩, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  all_goals cases boundary with
  | awaiting value resume =>
    obtain ⟨⟨_, _⟩, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    cases resume <;> cases ran <;>
      exact ⟨Nat.le_succ _, fun _ eq => by cases eq; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
  | ready reply next =>
    obtain ⟨world, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    first
    | cases next <;> cases ran <;> exact ⟨Nat.le_refl _, fun _ eq => by cases eq⟩
    | exact ih (head := e) (work := next.resume e.request)
        (r := {r with world, history := r.history ++ [⟨head, reply⟩]}) ran

private theorem enqueue_advances {phase : Phase} (ran : enqueue host phase head r = some t)
    (old : ∀ key, phase.tag = some key → key < r.nextRef) :
    r.nextRef ≤ t.nextRef ∧ ∀ key, t.phase.tag = some key → key < t.nextRef := by
  have later (advance : Advances r.nextRef t) :=
    And.intro advance.1 (fun key h => (advance.2 key h).2)
  cases phase with
  | suspendedStart => exact later (drive_advances (work := initial _ _) ran)
  | suspendedYield => exact later (drive_advances (work := unwrap _ _) ran)
  | completed => exact later (drive_advances (work := drain _) ran)
  | executing | awaitingReturn => cases ran; exact ⟨Nat.le_refl _, old⟩

theorem send_refs (sent : send host req s = some (p,t)) :
    t.refs = s.refs ++ [s.nextRef] := by
  obtain ⟨rfl, entry, _, same, order⟩ := send_fifo sent
  rw [order.refs, ← List.append_assoc, List.map_append, List.map_singleton, same]
  rfl

theorem send_fresh (sent : send host req s = some (p,t)) (fresh : s.Fresh) : t.Fresh := by
  have refs := send_refs sent
  obtain ⟨⟨pair, world⟩, _, ran⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨_, enqueued, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  obtain ⟨larger, tags⟩ := enqueue_advances enqueued
    (fun key eq => Nat.lt_of_lt_of_le (fresh.tagBound key eq) (Nat.le_add_right _ _))
  have growth : s.nextRef < t.nextRef :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) larger
  constructor
  · rw [refs]
    refine List.pairwise_append.mpr ⟨fresh.ordered, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    cases List.mem_singleton.mp hb
    exact fresh.bound a ha
  · intro q hq
    rw [refs] at hq
    rcases List.mem_append.mp hq with earlier | current
    · exact Nat.lt_trans (fresh.bound q earlier) growth
    · cases List.mem_singleton.mp current
      exact growth
  · exact tags

private theorem deliver_advances (ran : deliver host tag out s = some t) :
    Advances s.nextRef t := by
  cases phase : s.phase <;> simp only [deliver, phase] at ran <;> try contradiction
  all_goals split at ran <;> first | contradiction | exact drive_advances ran

theorem deliver_fresh (ran : deliver host tag out s = some t) (fresh : s.Fresh) : t.Fresh := by
  have refs : t.refs = s.refs := (deliver_fifo ran).2.refs
  have advance := deliver_advances ran
  refine ⟨by rw [refs]; exact fresh.ordered, ?_, fun key h => (advance.2 key h).2⟩
  intro p hp
  rw [refs] at hp
  exact Nat.lt_of_lt_of_le (fresh.bound p hp) advance.1

theorem deliver_once (ran : deliver host tag out s = some t) (fresh : s.Fresh)
    (second : Outcome) : deliver host tag second t = none := by
  cases h : deliver host tag second t with
  | none => rfl
  | some u =>
    have old := fresh.tagBound tag (deliver_fifo ran).1
    have new := (deliver_advances ran).2 tag (deliver_fifo h).1
    exact absurd old (Nat.not_lt.mpr new.1)

theorem step_fresh (ran : step host s = some t) (fresh : s.Fresh) : t.Fresh := by
  obtain ⟨⟨world, msg⟩, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  have updated : ({s with world} : State).Fresh := ⟨fresh.ordered, fresh.bound, fresh.tagBound⟩
  cases msg with
  | none => cases ran; exact updated
  | some pair =>
    obtain ⟨tag,out⟩ := pair
    exact deliver_fresh (tag := tag) (out := out) ran updated

theorem run_fresh {commands} (ran : run host commands s = some t) (fresh : s.Fresh) :
    t.Fresh := by
  induction commands generalizing s with
  | nil => cases ran; exact fresh
  | cons cmd cmds ih =>
    cases cmd with
    | request =>
      rw [run] at ran
      obtain ⟨⟨p,m⟩,sent,later⟩ := Option.bind_eq_some_iff.mp ran
      exact ih later (send_fresh sent fresh)
    | job =>
      rw [run] at ran
      obtain ⟨m,advanced,later⟩ := Option.bind_eq_some_iff.mp ran
      exact ih later (step_fresh advanced fresh)

theorem start_fresh (body : Body) (fresh : Ref) (world : Promises.State) :
    (start body fresh world).Fresh :=
  ⟨.nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem run_distinct {body : Body} {fresh : Ref} {world : Promises.State} {commands}
    (ran : run host commands (start body fresh world) = some t) :
    t.refs.Nodup :=
  (run_fresh ran (start_fresh _ _ _)).ordered.imp Nat.ne_of_lt

end ECMA.AsyncGenerators
