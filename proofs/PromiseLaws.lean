import Promise

/- Operational laws quantify over arbitrary heaps, queue prefixes,
   callbacks and outcomes. The executable transition relation has no
   unrolling limit on jobs or promise chains. -/
namespace ECMA.Promises
open Objects

section
variable {host : Host} {s t u : State} {p x : Ref} {pair : Resolver}
  {out : Outcome} {rs : List Reaction} {r : Reaction} {tag : Nat}

@[simp] theorem State.putStatus_here (s : State) (p : Ref) (v : Status) :
    (s.putStatus p v).promises p = some v := by simp [putStatus]

@[simp] theorem State.mark_here (s : State) (pair : Resolver) (flag : Bool) :
    (s.mark pair flag).cells pair.cell = some (pair.promise, flag) := by simp [mark]

theorem subscribe_pending (tag : Nat) (waiting : s.promises p = some (.pending rs)) :
    subscribe p tag s = some (s.putStatus p (.pending (rs ++ [.resume tag]))) := by
  simp [subscribe, register, waiting]

theorem register_settled (r : Reaction) (done : s.promises p = some (.settled out)) :
    register p r s = some {s with jobs := s.jobs ++ [.reaction r out]} := by
  cases out <;> simp [Status.settled, register] at done ⊢ <;> rw [done]

theorem subscribe_settled (tag : Nat) (done : s.promises p = some (.settled out)) :
    subscribe p tag s = some {s with jobs := s.jobs ++ [.reaction (.resume tag) out]} :=
  register_settled _ done

theorem step_resume (host : Host) {tail : List Job}
    (head : s.jobs = .reaction (.resume tag) out :: tail) :
    step host s = some ({s with jobs := tail}, some (tag, out)) := by
  simp [step, head, dispatch]

theorem native_reuse (host : Host) (fresh : Ref) (s : State) (p : Ref)
    (native : (s.promises p).isSome) : promiseResolve host fresh (.ref p) s = some (p, s) := by
  simp [promiseResolve, native]

theorem settle_fifo (out : Outcome) (waiting : s.promises p = some (.pending rs)) :
    settle p out s = some {
      (s.putStatus p (.settled out)).record (.settle p out) with
      jobs := s.jobs ++ rs.map (fun r => .reaction r out) } := by
  simp [settle, waiting]

theorem claim_used (first : State → Option State) (locked : s.cells pair.cell = some (pair.promise, true)) :
    claim pair s first = some s := by simp [claim, locked, _root_.guard]

theorem claim_open (first : State → Option State) (unused : s.cells pair.cell = some (pair.promise, false)) :
    claim pair s first = first (s.mark pair true) := by simp [claim, unused, _root_.guard]

theorem already_resolved (host : Host) (v : Val) (e : Abrupt)
    (locked : s.cells pair.cell = some (pair.promise, true)) :
    resolve host pair v s = some s ∧ reject pair e s = some s :=
  ⟨claim_used _ locked, claim_used _ locked⟩

theorem self_resolution (host : Host) (unused : s.cells pair.cell = some (pair.promise, false)) :
    resolve host pair (.ref pair.promise) s =
      settle pair.promise (.error (.error .typeError)) (s.mark pair true) := by
  rw [resolve, claim_open _ unused]
  simp [resolveValue]

-- A getter runs now, with the thenable as receiver. Its abrupt result
-- rejects the target using the heap and event trace at the throw.
theorem getter_throws {after : Heap} {err : Abrupt} {events : List Objects.Event}
    (unused : s.cells pair.cell = some (pair.promise, false))
    (different : x ≠ pair.promise) (ordinary : s.promises x = none)
    (failed : ordinaryGet host.hooks host.fuel x thenKey (.ref x) s.heap =
      some ⟨after, .error err, events⟩) :
    resolve host pair (.ref x) s = settle pair.promise (.error err)
      (((s.mark pair true).record (.getThen x)).objects (α := Val) ⟨after, .error err, events⟩) := by
  rw [resolve, claim_open _ unused]
  simp [resolveValue, different, State.mark, ordinary, failed, useThen]

theorem getter_callable {after : Heap} {f : Ref} {events : List Objects.Event}
    (unused : s.cells pair.cell = some (pair.promise, false))
    (different : x ≠ pair.promise) (ordinary : s.promises x = none)
    (got : ordinaryGet host.hooks host.fuel x thenKey (.ref x) s.heap =
      some ⟨after, .ok (.ref f), events⟩)
    (callable : host.function? (.ref f) = some f) :
    resolve host pair (.ref x) s = some {
      ((s.mark pair true).record (.getThen x)).objects ⟨after, .ok (Val.ref f), events⟩ with
      jobs := s.jobs ++ [.thenable pair.promise x f] } := by
  rw [resolve, claim_open _ unused]
  simp [resolveValue, different, State.mark, ordinary, got, useThen, callable, State.objects,
    State.record]

theorem getter_noncallable {after : Heap} {v : Val} {events : List Objects.Event}
    (unused : s.cells pair.cell = some (pair.promise, false))
    (different : x ≠ pair.promise) (ordinary : s.promises x = none)
    (got : ordinaryGet host.hooks host.fuel x thenKey (.ref x) s.heap =
      some ⟨after, .ok v, events⟩) (notFunction : host.function? v = none) :
    resolve host pair (.ref x) s = settle pair.promise (.ok (.ref x))
      (((s.mark pair true).record (.getThen x)).objects ⟨after, .ok v, events⟩) := by
  rw [resolve, claim_open _ unused]
  simp [resolveValue, different, State.mark, ordinary, got, useThen, notFunction]

theorem native_adoption (host : Host) (unused : s.cells pair.cell = some (pair.promise, false))
    (different : x ≠ pair.promise) (native : (s.promises x).isSome) :
    resolve host pair (.ref x) s = some {
      (s.mark pair true).record (.getThen x) with
      jobs := s.jobs ++ [.thenable pair.promise x host.promiseThen] } := by
  rw [resolve, claim_open _ unused]
  simp [resolveValue, different, State.mark, native, useThen, Host.function?, State.record]

-- The native thenable job captures a fresh, initially unused pair.
-- Its receiver's status is tested during dispatch, so settlement in
-- the interval since resolution is taken into account.
theorem issue_fresh (issued : issue p s = some (pair, t)) :
    s.cells pair.cell = none ∧ pair.promise = p ∧ t.cells pair.cell = some (p, false) ∧
    t.promises = s.promises ∧ t.jobs = s.jobs := by
  cases free : s.cells s.next with
  | some => simp [issue, free, _root_.guard] at issued; cases issued
  | none =>
    simp [issue, free, _root_.guard] at issued
    obtain ⟨rfl, rfl⟩ := issued
    simp [State.mark, free]

theorem adopt_pending (host : Host) (issued : issue p s = some (pair, t))
    (waiting : s.promises x = some (.pending rs)) :
    runThenable host p x host.promiseThen s = some
      ((t.record (.callThen x host.promiseThen pair)).putStatus x (.pending (rs ++ [.adopt pair]))) := by
  have exposed : (t.record (.callThen x host.promiseThen pair)).promises x = some (.pending rs) :=
    (congrFun (issue_fresh issued).2.2.2.1 x).trans waiting
  simp [runThenable, issued, exposed, register]

theorem adopt_settled (host : Host) (issued : issue p s = some (pair, t))
    (done : s.promises x = some (.settled out)) :
    runThenable host p x host.promiseThen s = some {
      t.record (.callThen x host.promiseThen pair) with
      jobs := s.jobs ++ [.reaction (.adopt pair) out] } := by
  obtain ⟨_, _, _, same, jobs⟩ := issue_fresh issued
  have exposed : (t.record (.callThen x host.promiseThen pair)).promises x = some (.settled out) :=
    (congrFun same x).trans done
  simp [runThenable, issued, exposed, register_settled _ exposed]
  exact jobs

-- Existing settlements and consumed resolving cells are permanent.
-- A synchronous action may append jobs but never replaces an older job.
def Retains (s t : State) : Prop :=
  (∀ p out, s.promises p = some (.settled out) → t.promises p = some (.settled out)) ∧
  (∀ k owner, s.cells k = some (owner, true) → t.cells k = some (owner, true))

def Appends (s t : State) : Prop := Retains s t ∧ ∃ more, t.jobs = s.jobs ++ more

theorem Retains.trans (left : Retains s t) (right : Retains t u) : Retains s u :=
  ⟨fun p out h => right.1 p out (left.1 p out h),
    fun k owner h => right.2 k owner (left.2 k owner h)⟩

theorem Appends.refl (s : State) : Appends s s :=
  ⟨⟨fun _ _ h => h, fun _ _ h => h⟩, [], (List.append_nil _).symm⟩

theorem Appends.trans (left : Appends s t) (right : Appends t u) : Appends s u := by
  obtain ⟨a, xs, first⟩ := left
  obtain ⟨b, ys, second⟩ := right
  exact ⟨a.trans b, xs ++ ys, by rw [second, first, List.append_assoc]⟩

private theorem append_jobs (s : State) (jobs : List Job) :
    Appends s {s with jobs := s.jobs ++ jobs} :=
  ⟨(Appends.refl s).1, jobs, rfl⟩

private theorem put_unsettled (v : Status)
    (openSlot : s.promises p = none ∨ ∃ waiters, s.promises p = some (.pending waiters)) :
    Appends s (s.putStatus p v) := by
  refine ⟨⟨?_, fun _ _ h => h⟩, [], (List.append_nil _).symm⟩
  intro q out done
  by_cases same : q = p
  · subst q
    rcases openSlot with absent | ⟨_, waiting⟩
    · simp [absent] at done
    · cases out <;> simp [waiting, Status.settled] at done
  · simp [State.putStatus, same, done]

private theorem mark_unused (flag : Bool)
    (unused : s.cells pair.cell = none ∨ s.cells pair.cell = some (pair.promise, false)) :
    Appends s (s.mark pair flag) := by
  refine ⟨⟨fun _ _ h => h, ?_⟩, [], (List.append_nil _).symm⟩
  intro k owner used
  by_cases same : k = pair.cell
  · subst k; rw [used] at unused; simp at unused
  · simp [State.mark, same, used]

theorem issue_appends (issued : issue p s = some (pair, t)) : Appends s t := by
  cases h : s.cells s.next with
  | some => simp [issue, h, _root_.guard] at issued; cases issued
  | none =>
    simp [issue, h, _root_.guard] at issued
    obtain ⟨_, rfl⟩ := issued
    exact mark_unused (pair := ⟨p, s.next⟩) false (.inl h)

theorem create_appends (created : create p s = some (pair, t)) : Appends s t := by
  cases h : s.promises p with
  | some => simp [create, h, _root_.guard] at created; cases created
  | none =>
    simp [create, h, _root_.guard] at created
    exact (put_unsettled (.pending []) (.inl h)).trans (issue_appends created)

theorem register_appends (registered : register p r s = some t) : Appends s t := by
  unfold register at registered
  split at registered
  · contradiction
  · rename_i waiters waiting
    cases registered
    exact put_unsettled _ (.inr ⟨waiters, waiting⟩)
  · cases registered; exact append_jobs _ _
  · cases registered; exact append_jobs _ _

theorem settle_appends (settled : settle p out s = some t) : Appends s t := by
  unfold settle at settled
  split at settled
  · rename_i waiters waiting
    cases settled
    exact (put_unsettled (.settled out) (.inr ⟨waiters, waiting⟩)).trans
      (append_jobs _ (waiters.map fun a => .reaction a out))
  · contradiction

theorem useThen_appends (used : useThen host p x out s = some t) : Appends s t := by
  unfold useThen at used
  split at used
  · exact settle_appends used
  · split at used
    · exact settle_appends used
    · cases used; exact append_jobs _ _

theorem resolveValue_appends {v : Val} (ran : resolveValue host p v s = some t) :
    Appends s t := by
  cases v with
  | prim => exact settle_appends ran
  | ref x =>
    by_cases self : x = p
    · subst x
      simp [resolveValue] at ran
      exact settle_appends ran
    cases status : s.promises x with
    | some =>
      simp only [resolveValue, self, ↓reduceIte, status, Option.isSome_some] at ran
      have step := useThen_appends ran
      exact step
    | none =>
      simp [resolveValue, self, status, Option.bind_eq_some_iff] at ran
      obtain ⟨got, _, applied⟩ := ran
      have step := useThen_appends applied
      exact step

theorem claim_progress {first : State → Option State}
    (progress : first (s.mark pair true) = some t → Appends (s.mark pair true) t)
    (ran : claim pair s first = some t) :
    Appends s t ∧ t.cells pair.cell = some (pair.promise, true) := by
  cases cell : s.cells pair.cell with
  | none => simp [claim, cell] at ran
  | some record =>
    obtain ⟨owner, used⟩ := record
    by_cases same : owner = pair.promise
    · subst owner
      cases used with
      | true =>
        rw [claim_used first cell] at ran
        cases ran
        exact ⟨.refl _, cell⟩
      | false =>
        rw [claim_open first cell] at ran
        have step := progress ran
        exact ⟨(mark_unused true (.inr cell)).trans step, step.1.2 _ _ (State.mark_here ..)⟩
    · simp [claim, cell, same, _root_.guard] at ran
      cases ran

theorem resolve_progress {v : Val} (ran : resolve host pair v s = some t) :
    Appends s t ∧ t.cells pair.cell = some (pair.promise, true) :=
  claim_progress (fun h => resolveValue_appends h) ran

theorem reject_progress {err : Abrupt} (ran : reject pair err s = some t) :
    Appends s t ∧ t.cells pair.cell = some (pair.promise, true) :=
  claim_progress (fun h => settle_appends h) ran

theorem forward_progress (ran : forward host pair out s = some t) :
    Appends s t ∧ t.cells pair.cell = some (pair.promise, true) := by
  cases out with
  | ok => exact resolve_progress ran
  | error => exact reject_progress ran

-- Covers resolve/resolve, reject/reject and both crossed orders. It
-- also covers a promise that is still pending after the first call.
theorem first_call_wins (again : Outcome) (ran : forward host pair out s = some t) :
    forward host pair again t = some t := by
  have locked := (forward_progress ran).2
  cases again <;> exact claim_used _ locked

theorem runBody_appends {body : List Command} (ran : runBody host pair body s = some t) :
    Appends s t := by
  induction body generalizing s with
  | nil => cases ran; exact .refl _
  | cons command rest ih =>
    cases command with
    | resolve =>
      obtain ⟨middle, first, later⟩ := Option.bind_eq_some_iff.mp ran
      exact (resolve_progress first).1.trans (ih later)
    | reject =>
      obtain ⟨middle, first, later⟩ := Option.bind_eq_some_iff.mp ran
      exact (reject_progress first).1.trans (ih later)
    | raise => exact (reject_progress ran).1
    | effect =>
      rw [runBody] at ran
      obtain ⟨result, _, ran⟩ := Option.bind_eq_some_iff.mp ran
      split at ran
      · have next := ih ran
        exact next
      · have rejected := (reject_progress ran).1
        exact rejected

theorem runThenable_appends {f : Ref} (ran : runThenable host p x f s = some t) :
    Appends s t := by
  unfold runThenable at ran
  obtain ⟨⟨pair, middle⟩, issued, ran⟩ := Option.bind_eq_some_iff.mp ran
  have first := issue_appends issued
  dsimp only at ran
  split at ran
  · split at ran
    · have next := (reject_progress ran).1
      exact first.trans next
    · have next := register_appends ran
      exact first.trans next
  · obtain ⟨body, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    have next := runBody_appends ran
    exact first.trans next

theorem runHandler_appends {fn : Option Ref} (ran : runHandler host pair fn out s = some t) :
    Appends s t := by
  cases fn with
  | none => exact (forward_progress ran).1
  | some =>
    obtain ⟨result, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    have next := (forward_progress ran).1
    exact next

variable {resumed : Option Resume}

theorem dispatch_appends {job : Job} (ran : dispatch host job s = some (t, resumed)) :
    Appends s t := by
  cases job with
  | thenable =>
    obtain ⟨_, step, same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    exact runThenable_appends step
  | reaction reaction arg =>
    cases reaction with
    | resume => cases ran; exact .refl _
    | adopt =>
      obtain ⟨_, step, same⟩ := Option.bind_eq_some_iff.mp ran
      cases same
      exact (forward_progress step).1
    | handlers =>
      obtain ⟨_, step, same⟩ := Option.bind_eq_some_iff.mp ran
      cases same
      exact runHandler_appends step

-- One dispatch consumes exactly the old head. Any jobs that it
-- schedules are behind *all* jobs previously waiting for their turn.
theorem step_fifo (ran : step host s = some (t, resumed)) :
    ∃ job tail, s.jobs = job :: tail ∧ dispatch host job {s with jobs := tail} = some (t, resumed) ∧
      ∃ more, t.jobs = tail ++ more := by
  unfold step at ran
  split at ran
  · contradiction
  · exact ⟨_, _, by assumption, ran, (dispatch_appends ran).2⟩

theorem step_retains (ran : step host s = some (t, resumed)) : Retains s t := by
  obtain ⟨_, _, _, dispatched, _⟩ := step_fifo ran
  exact (dispatch_appends dispatched).1

theorem construct_appends {body : List Command} (ran : construct host p body s = some t) :
    Appends s t := by
  obtain ⟨⟨_, _⟩, formed, ran⟩ := Option.bind_eq_some_iff.mp ran
  exact (create_appends formed).trans (runBody_appends ran)

theorem chain_appends {ok err : Val} (ran : chain host p x ok err s = some t) :
    Appends s t := by
  obtain ⟨⟨_, _⟩, formed, ran⟩ := Option.bind_eq_some_iff.mp ran
  exact (create_appends formed).trans (register_appends ran)

theorem promiseResolve_appends {v : Val} (ran : promiseResolve host p v s = some (x, t)) :
    Appends s t := by
  unfold promiseResolve at ran
  split at ran
  · split at ran
    · cases ran; exact .refl _
    · obtain ⟨⟨_, _⟩, formed, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨_, resolved, eq⟩ := Option.bind_eq_some_iff.mp ran
      cases eq
      exact (create_appends formed).trans (resolve_progress resolved).1
  · obtain ⟨⟨_, _⟩, formed, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, resolved, eq⟩ := Option.bind_eq_some_iff.mp ran
    cases eq
    exact (create_appends formed).trans (resolve_progress resolved).1

end

-- External promise operations may be interleaved with the host's job
-- turns. The permanence theorem does not require quiescence or fairness.
inductive Transition (host : Host) : State → State → Prop where
  | allocate (h : create p s = some (pair, t)) : Transition host s t
  | executor (h : construct host p body s = some t) : Transition host s t
  | callPair (h : forward host pair out s = some t) : Transition host s t
  | attach (h : register p r s = some t) : Transition host s t
  | thenCall (h : chain host p fresh ok err s = some t) : Transition host s t
  | intrinsic {value : Val} (h : promiseResolve host fresh value s = some (p, t)) : Transition host s t
  | job (h : step host s = some (t, delivered)) : Transition host s t

-- Keep the order of dispatched jobs observable. Between two dispatches
-- we allow arbitrary synchronous actions satisfying Appends, including
-- every supported external operation above.
inductive QueueTrace (host : Host) : State → List Job → State → Prop where
  | stop (s) : QueueTrace host s [] s
  | sync (change : Appends s u) (rest : QueueTrace host u seen t) : QueueTrace host s seen t
  | turn (head : s.jobs = job :: tail) (ran : step host s = some (u, result))
      (rest : QueueTrace host u seen t) : QueueTrace host s (job :: seen) t

variable {host : Host} {s t u : State} {p : Ref} {pair : Resolver} {out : Outcome}

theorem QueueTrace.append {left right : List Job}
    (first : QueueTrace host s left t) (last : QueueTrace host t right u) :
    QueueTrace host s (left ++ right) u := by
  induction first with
  | stop => exact last
  | sync change _ ih => exact .sync change (ih last)
  | turn head ran _ ih => exact .turn head ran (ih last)

theorem Transition.trace (one : Transition host s t) : ∃ seen, QueueTrace host s seen t := by
  cases one with
  | allocate made => exact ⟨[], .sync (create_appends made) (.stop _)⟩
  | executor run => exact ⟨[], .sync (construct_appends run) (.stop _)⟩
  | callPair ran => exact ⟨[], .sync (forward_progress ran).1 (.stop _)⟩
  | attach attached => exact ⟨[], .sync (register_appends attached) (.stop _)⟩
  | thenCall next => exact ⟨[], .sync (chain_appends next) (.stop _)⟩
  | intrinsic resolved => exact ⟨[], .sync (promiseResolve_appends resolved) (.stop _)⟩
  | job ran =>
    obtain ⟨job, _, head, _⟩ := step_fifo ran
    exact ⟨[job], .turn head ran (.stop _)⟩

theorem trace_of_run (run : Relation.TransGen (Transition host) s t) :
    ∃ seen, QueueTrace host s seen t := by
  induction run with
  | single one => exact one.trace
  | tail _ last ih =>
    obtain ⟨_, first⟩ := ih
    obtain ⟨_, finalTurn⟩ := last.trace
    exact ⟨_, first.append finalTurn⟩

theorem QueueTrace.fifo {seen : List Job} (trace : QueueTrace host s seen t) :
    ∃ more, seen ++ t.jobs = s.jobs ++ more := by
  induction trace with
  | stop => exact ⟨[], by simp⟩
  | sync change _ ih =>
    obtain ⟨now, first⟩ := change.2
    obtain ⟨later, last⟩ := ih
    exact ⟨now ++ later, by rw [last, first, List.append_assoc]⟩
  | turn head ran _ ih =>
    obtain ⟨_, _, first, _, now, queued⟩ := step_fifo ran
    obtain ⟨later, last⟩ := ih
    rw [head] at first
    obtain ⟨rfl, rfl⟩ := List.cons.inj first
    exact ⟨now ++ later, by simp only [List.cons_append, last, queued, head, List.append_assoc]⟩

theorem QueueTrace.dispatched {seen : List Job} (trace : QueueTrace host s seen t)
    (enough : s.jobs.length ≤ seen.length) : seen.take s.jobs.length = s.jobs := by
  obtain ⟨more, fifo⟩ := trace.fifo
  have eq := congrArg (List.take s.jobs.length) fifo
  rw [List.take_append_of_le_length enough, List.take_append_of_le_length (Nat.le_refl _),
    List.take_length] at eq
  exact eq

theorem Transition.retains (h : Transition host s t) : Retains s t := by
  cases h with
  | allocate made => exact (create_appends made).1
  | executor run => exact (construct_appends run).1
  | callPair ran => exact (forward_progress ran).1.1
  | attach attached => exact (register_appends attached).1
  | thenCall next => exact (chain_appends next).1
  | intrinsic resolved => exact (promiseResolve_appends resolved).1
  | job ran => exact step_retains ran

theorem permanent (run : Relation.TransGen (Transition host) s t) : Retains s t := by
  induction run with
  | single one => exact one.retains
  | tail _ last ih => exact ih.trans last.retains

theorem settled_forever (run : Relation.TransGen (Transition host) s t)
    (done : s.promises p = some (.settled out)) : t.promises p = some (.settled out) :=
  (permanent run).1 p out done

theorem locked_forever (first : forward host pair out s = some t)
    (run : Relation.TransGen (Transition host) t u) (again : Outcome) :
    forward host pair again u = some u := by
  have locked := (permanent run).2 pair.cell pair.promise (forward_progress first).2
  cases again <;> exact claim_used _ locked

end ECMA.Promises
