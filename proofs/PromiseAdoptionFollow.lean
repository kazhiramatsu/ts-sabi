import PromiseAdoption

/- Two FIFO jobs follow a returned native promise. The thenable job
   creates a fresh resolving pair for the original target, and the
   subsequent adoption reaction delivers the child's outcome. -/
namespace ECMA.PromiseAdoption
open Objects
open Promises (Host Job Resolver)
open PromiseChains (World Space Pending Ready Link promise promise_ne one front carry)
open PromiseChains.Finally (complete completes)

structure Frame (k : Nat) (tail : List Link) (s : World) : Prop where
  free : Space (k + tail.length) s
  pending : Pending k tail s
  target : s.promises (promise k) = some (.pending (front k tail))

namespace Follow

def pair (s : World) (k : Nat) : Resolver := ⟨promise k,s.next⟩

def entered (s : World) (k : Nat) (child : Ref) (out : Result) : World :=
  let fresh := pair s k
  let marked := (s.mark fresh false).record (.callThen child 0 fresh)
  {marked with next := s.next+1, jobs := [.reaction (.adopt fresh) out.outcome]}

def finalState (s : World) (k : Nat) (child : Ref) (out : Result) (tail : List Link) :=
  complete (pair s k) out (front k tail) {entered s k child out with jobs := []}

section
variable {s : World} {k : Nat} {child : Ref} {tail : List Link} {out : Result}

theorem first (frame : Frame k tail s)
    (queue : s.jobs = [.thenable (promise k) child 0])
    (settled : s.promises child = some (.settled out.outcome)) :
    one (carry out.outcome) s = some (entered s k child out) := by
  let start := {s with jobs := []}
  have fresh : start.cells start.next = none := frame.free.cells _ .refl
  have issued : Promises.issue (promise k) start =
      some (pair s k,{start.mark (pair s k) false with next := start.next+1}) := by
    simp only [Promises.issue,fresh,Option.isNone_none,_root_.guard,↓reduceIte]
    rfl
  have done : start.promises child = some (.settled out.outcome) := settled
  have ran := Promises.adopt_settled (carry out.outcome) issued done
  change s.jobs = [.thenable (promise k) child (carry out.outcome).promiseThen] at queue
  simp only [one,Promises.step,queue,Promises.dispatch,Option.bind_eq_bind]
  rw [ran]
  rfl

theorem second (frame : Frame k tail s) (child : Ref) (out : Result) :
    one (carry out.outcome) (entered s k child out) =
      some (finalState s k child out tail) := by
  let t := {entered s k child out with jobs := []}
  have unused : t.cells (pair s k).cell = some ((pair s k).promise,false) := by
    simp [t,entered,Promises.State.record]
  have waiting : t.promises (pair s k).promise = some (.pending (front k tail)) := frame.target
  have done := completes (carry out.outcome) out unused waiting
  have head : (entered s k child out).jobs = [.reaction (.adopt (pair s k)) out.outcome] := rfl
  simp only [one,Promises.step,head,Promises.dispatch,Option.bind_eq_bind]
  rw [done]
  rfl

theorem restored (frame : Frame k tail s) (child : Ref) (out : Result) :
    Ready k out tail (finalState s k child out tail) := by
  have upper := frame.free.above
  refine ⟨?_,rfl,PromiseChains.Finally.transfer frame.pending ?_,?_⟩
  · simp [finalState,complete,pair,Promises.State.record]
  · intro j higher limit
    have less : j < s.next := by omega
    simp [finalState,complete,pair,entered,Promises.State.record,Promises.State.putStatus,
      Promises.State.mark,Nat.ne_of_lt less,promise_ne (Nat.ne_of_gt higher)]
  · refine ⟨show k+tail.length < s.next+1 by omega,?_,?_⟩
    · intro j later
      change s.next+1 ≤ j at later
      simp [finalState,complete,pair,entered,Promises.State.record,Promises.State.putStatus,
        Promises.State.mark,promise_ne (show j ≠ k by omega),frame.free.promises j (by omega)]
    · intro j later
      change s.next+1 ≤ j at later
      simp [finalState,complete,pair,entered,Promises.State.record,Promises.State.putStatus,
        Promises.State.mark,Nat.ne_of_gt later,frame.free.cells j (by omega)]

theorem finish (frame : Frame k tail s)
    (queue : s.jobs = [.thenable (promise k) child 0])
    (settled : s.promises child = some (.settled out.outcome)) :
    ∃ result, dispatch [carry out.outcome,carry out.outcome] s = some result ∧
      Ready k out tail result.last := by
  have begin := first frame queue settled
  have done := second frame child out
  let jobs := [Job.thenable (promise k) child 0,.reaction (.adopt (pair s k)) out.outcome]
  refine ⟨⟨jobs,finalState s k child out tail⟩,?_,restored frame child out⟩
  have head : (entered s k child out).jobs = [.reaction (.adopt (pair s k)) out.outcome] := rfl
  simp [dispatch,queue,begin,head,done,jobs]

end
end Follow
end ECMA.PromiseAdoption
