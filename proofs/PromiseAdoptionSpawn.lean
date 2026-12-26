import PromiseAdoptionFollow

/- The head reaction owns the synchronous creation of its result. Its
   fresh native promise and optional child can append jobs behind that
   head. No queued job runs during the pure handler computation. The
   handler event in the promise model records the returned value's
   handoff to the outer resolving pair. -/
namespace ECMA.PromiseAdoption
open Objects
open Promises (Host Job Resolver Outcome)
open PromiseChains (World Space Pending Ready Link promise resolver promise_ne one front carry
  onFulfilled onRejected)
open PromiseChains.Finally (complete completes invoked chosen)

structure Open (k : Nat) (tail : List Link) (s : World) : Prop extends Frame k tail s where
  unused : s.cells k = some (promise k,false)

section
variable {s t : World} {k : Nat} {tail : List Link} {child : Ref} {arg : Outcome}
    {good bad : Option Ref} {fn : Ref} {jobs : List Job}

theorem Open.extend (before : Open k tail s) (space : Space (k+tail.length) t)
    (old : ∀ j, j < s.next → t.cells j = s.cells j ∧ t.promises (promise j) = s.promises (promise j)) :
    Open k tail t := by
  have bound := before.free.above
  have target := old k (by omega)
  exact ⟨⟨space,PromiseChains.Finally.transfer before.pending (fun j _ le => old j (by omega)),
    target.2.trans before.target⟩,target.1.trans before.unused⟩

def allocated (s : World) :=
  let n := s.next
  let w := s.putStatus (promise n) (.pending [])
  {w.mark (resolver n) false with next := n+1}

theorem allocate {last : Nat} (free : Space last s) :
    Promises.create (promise s.next) s = some (resolver s.next,allocated s) := by
  simp [Promises.create,Promises.issue,allocated,resolver,Promises.State.putStatus,
    free.promises _ .refl,free.cells _ .refl,_root_.guard]

theorem allocated_open (before : Open k tail s) : Open k tail (allocated s) := by
  have upper := before.free.above
  apply before.extend
  · refine ⟨show k + tail.length < s.next+1 by omega,?_,?_⟩
    · intro j le
      change s.next+1 ≤ j at le
      simp [allocated,Promises.State.mark,Promises.State.putStatus,
        promise_ne (Nat.ne_of_gt le),before.free.promises j (by omega)]
    · intro j le
      change s.next+1 ≤ j at le
      simp [allocated,resolver,Promises.State.mark,Promises.State.putStatus,
        Nat.ne_of_gt le,before.free.cells j (by omega)]
  · intro j lt
    simp [allocated,resolver,Promises.State.mark,Promises.State.putStatus,
      Nat.ne_of_lt lt,promise_ne (Nat.ne_of_lt lt)]

def spawn (s : World) (out : Result) : Option World := do
  let (pair,t) ← Promises.create (promise s.next) s
  Promises.forward (carry out.outcome) pair out.outcome t

def seeded (s : World) (out : Result) := complete (resolver s.next) out [] (allocated s)

theorem spawned {last : Nat} (free : Space last s) (out : Result) :
    spawn s out = some (seeded s out) := by
  rw [spawn,allocate free]
  change Promises.forward _ _ _ (allocated s) = _
  apply completes
  · simp [allocated,Promises.State.mark]
  · simp [allocated,resolver,Promises.State.mark]

theorem spawn_appends {out : Result} (ok : spawn s out = some t) : Promises.Appends s t := by
  obtain ⟨⟨pair,u⟩,created,done⟩ := Option.bind_eq_some_iff.mp ok
  exact (Promises.create_appends created).trans (Promises.forward_progress done).1

theorem seeded_open (before : Open k tail s) (out : Result) : Open k tail (seeded s out) := by
  have upper := before.free.above
  apply before.extend
  · refine ⟨show k + tail.length < s.next+1 by omega,?_,?_⟩
    · intro j le
      change s.next+1 ≤ j at le
      simp [seeded,complete,allocated,resolver,Promises.State.mark,Promises.State.putStatus,
        Promises.State.record,promise_ne (Nat.ne_of_gt le),before.free.promises j (by omega)]
    · intro j le
      change s.next+1 ≤ j at le
      simp [seeded,complete,allocated,resolver,Promises.State.mark,Promises.State.putStatus,
        Promises.State.record,Nat.ne_of_gt le,before.free.cells j (by omega)]
  · intro j lt
    simp [seeded,complete,allocated,resolver,Promises.State.mark,Promises.State.putStatus,
      Promises.State.record,Nat.ne_of_lt lt,promise_ne (Nat.ne_of_lt lt)]

theorem seeded_status (s : World) (out : Result) :
    (seeded s out).promises (promise s.next) = some (.settled out.outcome) := by
  simp [seeded,complete,resolver,Promises.State.record]

theorem seeded_jobs (s : World) (out : Result) : (seeded s out).jobs = s.jobs := by
  simp [seeded,complete,allocated,Promises.State.mark,Promises.State.putStatus]

def returned (s : World) (k : Nat) (child fn : Ref) (arg : Outcome) (tail : List Job) : World :=
  let waiting := ((invoked s tail fn arg).mark (resolver k) true).record (.getThen child)
  {waiting with jobs := tail ++ [.thenable (promise k) child 0]}

theorem returned_step (before : Open k tail s)
    (head : s.jobs = .reaction (.handlers (resolver k) good bad) arg :: jobs)
    (select : chosen good bad arg = some fn)
    (separate : child ≠ promise k) (native : (s.promises child).isSome) :
    one (carry (.ok (.ref child))) s = some (returned s k child fn arg jobs) := by
  rw [PromiseChains.Finally.handler _ head select]
  exact Promises.native_adoption _ (pair := resolver k) (s := invoked s jobs fn arg)
    before.unused separate native

theorem returned_frame (before : Open k tail s) (child fn : Ref) (arg : Outcome) (jobs : List Job) :
    Frame k tail (returned s k child fn arg jobs) := by
  have upper := before.free.above
  refine ⟨⟨before.free.above,before.free.promises,?_⟩,PromiseChains.Finally.transfer
    before.pending ?_,before.target⟩
  · intro j le
    change s.next ≤ j at le
    simp [returned,invoked,resolver,Promises.State.mark,Promises.State.record,
      show j ≠ k by omega,before.free.cells j le]
  · intro j gt _
    simp [returned,invoked,resolver,Promises.State.mark,Promises.State.record,Nat.ne_of_gt gt]

end
end ECMA.PromiseAdoption
