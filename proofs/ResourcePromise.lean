import ResourceDispose

/- Closed FIFO job semantics of disposal. No external callback is on
   the queue. A successful asynchronous method, a fallback wrapper and
   the synthetic await for nullish resources all supply undefined. A
   failed asynchronous method supplies the exact thrown reason. Each
   wait goes through a native promise, a resume reaction and one step.
   Heap identities and function references are below the fresh range. -/
namespace ECMA.Resources
open Objects
open Promises (Host Resolver Job QueueTrace Outcome)

def resumed : Option Abrupt → Outcome
  | none => .ok .undef
  | some error => .error error

def waitFor (host : Host) (fresh : Ref) (s : Promises.State) (error : Option Abrupt) :
    Option (Promises.State × Option Promises.Resume) := do
  let (pair,created) ← Promises.create fresh s
  let settled ← Promises.forward host pair (resumed error) created
  let (id,native) ← Promises.promiseResolve host (fresh+1) (.ref fresh) settled
  let waiting ← Promises.subscribe id fresh native
  Promises.step host waiting

def replay (host : Host) (fresh : Ref) (s : Promises.State) : List Event → Option Promises.State
  | [] => some s
  | .call receiver method _ :: rest =>
    replay host fresh (s.record (.object (.call method (.ref receiver) []))) rest
  | .wait reason :: rest => do
    let (t,some (tag,_)) ← waitFor host fresh s reason | none
    _root_.guard (tag == fresh)
    replay host (fresh+1) t rest

def jobs (fresh : Ref) : List Event → List Job
  | [] => []
  | .call _ _ _ :: rest => jobs fresh rest
  | .wait reason :: rest =>
    .reaction (.resume fresh) (resumed reason) :: jobs (fresh+1) rest

theorem jobs_length (fresh : Ref) (events : List Event) :
    (jobs fresh events).length = (events.filterMap Event.awaited).length := by
  induction events generalizing fresh with
  | nil => rfl
  | cons event tail ih => cases event <;> simp [jobs,List.filterMap_cons,Event.awaited,ih]

def root : Resolver := ⟨1,0⟩

def initial (heap : Heap) : Promises.State := {
  heap
  promises := fun p => if p = 1 then some (.pending []) else none
  cells := fun k => if k = 0 then some (1,false) else none
  next := 1 }

structure Ready (fresh : Ref) (s : Promises.State) : Prop where
  promise : s.promises 1 = some (.pending [])
  openCell : s.cells 0 = some (1,false)
  later : 1 < fresh
  after : 0 < s.next
  refs : ∀ p, fresh ≤ p → s.promises p = none
  cells : ∀ k, s.next ≤ k → s.cells k = none
  quiet : s.jobs = []

theorem initial_created (heap : Heap) :
    Promises.create 1 {heap} = some (root,initial heap) := by rfl'

theorem initial_ready (heap : Heap) {fresh : Ref} (later : 1 < fresh) :
    Ready fresh (initial heap) := by
  refine ⟨rfl,rfl,later,by exact Nat.zero_lt_one,?_,?_,rfl⟩
  · intro p bound
    simp [initial,Nat.ne_of_gt (Nat.lt_of_lt_of_le later bound)]
  · intro k bound
    simp [initial,Nat.ne_of_gt (show 0 < k from bound)]

private def begun (fresh : Ref) (s : Promises.State) : Promises.State :=
  { (s.putStatus fresh (.pending [])).mark ⟨fresh,s.next⟩ false with next := s.next + 1 }

private def finished (fresh : Ref) (s : Promises.State) (reason : Option Abrupt) : Promises.State :=
  let paid := (begun fresh s).mark ⟨fresh,s.next⟩ true
  let updated := paid.putStatus fresh (.settled (resumed reason))
  {updated.record (.settle fresh (resumed reason)) with jobs := []}

section
variable {fresh : Ref} {s : Promises.State} {host : Host}

private theorem allocated (ok : Ready fresh s) :
    Promises.create fresh s = some (⟨fresh,s.next⟩,begun fresh s) := by
  simp [Promises.create,Promises.issue,begun,_root_.guard,ok.refs fresh .refl,
    Promises.State.putStatus,ok.cells s.next .refl]

private theorem resolved (host : Host) (ok : Ready fresh s) (reason : Option Abrupt) :
    Promises.forward host ⟨fresh,s.next⟩ (resumed reason) (begun fresh s) =
      some (finished fresh s reason) := by
  cases reason <;>
    simp [resumed,Promises.forward,Promises.resolve,Promises.resolveValue,Promises.reject,
      Promises.claim,Promises.settle,Promises.State.mark,Promises.State.putStatus,
      Promises.State.record,Promises.Status.settled,finished,begun,Val.undef,_root_.guard,ok.quiet]

-- A synthetic Await(undefined) and a newly created, already fulfilled
-- Promise<void> lead to the same queue and the same wrapper state.
theorem synthetic_await (host : Host) (ok : Ready fresh s) :
    ∃ t, Promises.promiseResolve host fresh .undef s = some (fresh,t) ∧
      (do let (pair,u) ← Promises.create fresh s
          Promises.forward host pair (.ok .undef) u) = some t := by
  have result := resolved host ok none
  change Promises.resolve host ⟨fresh,s.next⟩ .undef (begun fresh s) =
    some (finished fresh s none) at result
  refine ⟨finished fresh s none,?_,?_⟩
  · simp [Promises.promiseResolve,allocated ok,show Val.undef = Val.prim .undef from rfl] at result ⊢
    rw [result]
    rfl
  · simp [allocated ok,Promises.forward,result]

private theorem finished_ready (ok : Ready fresh s) (reason : Option Abrupt) :
    Ready (fresh+1) (finished fresh s reason) := by
  refine ⟨?_,?_,Nat.lt_succ_of_lt ok.later,Nat.lt_succ_of_lt ok.after,?_,?_,rfl⟩
  · simp [finished,begun,Promises.State.record,Promises.State.mark,Promises.State.putStatus,
      Nat.ne_of_lt ok.later,ok.promise]
  · simp [finished,begun,Promises.State.record,Promises.State.mark,Promises.State.putStatus,
      Nat.ne_of_lt ok.after,ok.openCell]
  · intro p bound
    simp [finished,begun,Promises.State.record,Promises.State.mark,Promises.State.putStatus,
      Nat.ne_of_gt bound,ok.refs p (Nat.le_of_lt bound)]
  · intro k bound
    change s.next+1 ≤ k at bound
    simp [finished,begun,Promises.State.record,Promises.State.mark,Promises.State.putStatus,
      Nat.ne_of_gt bound,ok.cells k (Nat.le_of_lt bound)]

theorem wait_exact (host : Host) (ok : Ready fresh s) (reason : Option Abrupt) :
    ∃ t, waitFor host fresh s reason = some (t,some (fresh,resumed reason)) ∧
      Ready (fresh+1) t ∧ t.heap = s.heap ∧
      QueueTrace host s [.reaction (.resume fresh) (resumed reason)] t := by
  let t := finished fresh s reason
  have done : t.promises fresh = some (.settled (resumed reason)) := by
    simp [t,finished,Promises.State.record]
  have native := Promises.native_reuse host (fresh+1) t fresh (by rw [done]; rfl)
  have attached := Promises.subscribe_settled fresh done
  have quiet := (finished_ready ok reason).quiet
  change t.jobs = [] at quiet
  rw [quiet,List.nil_append] at attached
  let job := Job.reaction (.resume fresh) (resumed reason)
  have step : Promises.step host {t with jobs := [job]} =
      some (t,some (fresh,resumed reason)) := by
    have head : ({t with jobs := [job]} : Promises.State).jobs = job :: [] := rfl
    have stepped := Promises.step_resume host (tag := fresh) (out := resumed reason) head
    simpa [job,show ({t with jobs := []} : Promises.State) = t from by rw [← quiet]] using stepped
  refine ⟨t,?_,finished_ready ok reason,rfl,?_⟩
  · simp [waitFor,allocated ok,resolved host ok reason,show finished fresh s reason = t from rfl,
      native,attached,step,job]
  · exact .sync (Promises.create_appends (allocated ok))
      (.sync (Promises.forward_progress (resolved host ok reason)).1
        (.sync (Promises.register_appends attached) (.turn rfl step (.stop _))))

theorem replay_total (host : Host) (ok : Ready fresh s) (events : List Event) :
    ∃ t, replay host fresh s events = some t ∧
      Ready (fresh + (jobs fresh events).length) t ∧ t.heap = s.heap ∧
      QueueTrace host s (jobs fresh events) t := by
  induction events generalizing fresh s with
  | nil => exact ⟨s,rfl,ok,rfl,.stop _⟩
  | cons event tail ih =>
    cases event with
    | call receiver method error =>
      let next := s.record (.object (.call method (.ref receiver) []))
      have ready : Ready fresh next :=
        ⟨ok.promise,ok.openCell,ok.later,ok.after,ok.refs,ok.cells,ok.quiet⟩
      obtain ⟨t,ran,after,heap,trace⟩ := ih ready
      have change : Promises.Appends s next := by
        refine ⟨⟨fun _ _ h => h,fun _ _ h => h⟩,[],?_⟩
        exact (List.append_nil _).symm
      exact ⟨t,ran,after,heap,.sync change trace⟩
    | wait reason =>
      obtain ⟨mid,run,ready,heap,first⟩ := wait_exact host ok reason
      obtain ⟨t,later,after,kept,trace⟩ := ih ready
      refine ⟨t,?_,?_,kept.trans heap,first.append trace⟩
      · simp [replay,run,_root_.guard,later]
      · rw [jobs,List.length_cons,show fresh + ((jobs (fresh+1) tail).length + 1) =
          fresh + 1 + (jobs (fresh+1) tail).length by
            rw [Nat.add_comm _ 1,Nat.add_assoc]]
        exact after

end

abbrev Answer := Except Abrupt Int

def outcome : Answer → Outcome
  | .ok n => .ok (.big n)
  | .error e => .error e

def run (host : Host) (first : Ref) (heap : Heap) (events : List Event) (answer : Answer) :
    Option Promises.State := do
  let (outer,s) ← Promises.create root.promise {heap}
  let t ← replay host first s events
  Promises.forward host outer (outcome answer) t

private theorem finish_exact (host : Host) {s : Promises.State} {fresh : Ref} (ok : Ready fresh s)
    (answer : Answer) :
    ∃ t, Promises.forward host root (outcome answer) s = some t ∧
      t.promises 1 = some (.settled (outcome answer)) ∧ t.jobs = [] ∧ t.heap = s.heap := by
  let paid := s.mark root true
  let t := (paid.putStatus 1 (.settled (outcome answer))).record (.settle 1 (outcome answer))
  refine ⟨t,?_,?_,ok.quiet,rfl⟩
  · cases answer <;> simp [outcome,Promises.forward,Promises.resolve,Promises.resolveValue,
      Promises.reject,Promises.claim,Promises.settle,Promises.State.mark,Promises.State.putStatus,
      Promises.State.record,t,paid,root,Val.big,_root_.guard,ok.promise,ok.openCell] <;> rfl
  · simp [t,Promises.State.record]

theorem run_total (host : Host) {first : Ref} (later : 1 < first) (heap : Heap)
    (events : List Event) (answer : Answer) :
    ∃ t, run host first heap events answer = some t ∧
      t.promises 1 = some (.settled (outcome answer)) ∧ t.jobs = [] ∧
      t.heap = heap ∧ QueueTrace host {heap} (jobs first events) t := by
  obtain ⟨s,ran,ready,kept,trace⟩ := replay_total host (initial_ready heap later) events
  obtain ⟨t,last,settled,quiet,same⟩ := finish_exact host ready answer
  refine ⟨t,?_,settled,quiet,same.trans kept,?_⟩
  · simp [run,show root.promise = 1 from rfl,initial_created,ran,last]
  · have done := trace.append (.sync (Promises.forward_progress last).1 (.stop _))
    rw [List.append_nil] at done
    exact .sync (Promises.create_appends (initial_created heap)) done

end ECMA.Resources
