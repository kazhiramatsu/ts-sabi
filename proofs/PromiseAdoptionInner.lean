import PromiseAdoptionSpawn

/- A returned chain can contain its own selected handler. Its reaction
   is queued during the outer call, ahead of the adoption job. This is
   why its handler can change the value or throw before the outer pair
   subscribes. A rejected seed uses catch, a fulfilled seed uses then. -/
namespace ECMA.PromiseAdoption.Inner
open Objects
open Promises (Job Reaction Outcome)
open PromiseChains (World Space Link promise resolver promise_ne one carry onFulfilled onRejected)
open PromiseChains.Finally (complete completes invoked chosen)

def good (n : Nat) : Result → Option Ref
  | .success _ => some (onFulfilled n)
  | .failure _ => none

def bad (n : Nat) : Result → Option Ref
  | .success _ => none
  | .failure _ => some (onRejected n)

def fn (n : Nat) : Result → Ref
  | .success _ => onFulfilled n
  | .failure _ => onRejected n

theorem selected (n : Nat) (seed : Result) :
    chosen (good n seed) (bad n seed) seed.outcome = some (fn n seed) := by
  cases seed <;> rfl

def reaction (n child : Nat) (seed : Result) : Reaction :=
  .handlers (resolver child) (good n seed) (bad n seed)

def job (n child : Nat) (seed : Result) : Job :=
  .reaction (reaction n child seed) seed.outcome

def install (s : World) (n : Nat) (seed out : Result) : Option World :=
  let value := fun id : Option Ref => (id.map Val.ref).getD .undef
  Promises.chain (carry out.outcome) (promise n) (promise s.next)
    (value (good n seed)) (value (bad n seed)) s

def attached (s : World) (n : Nat) (seed : Result) : World :=
  {allocated s with jobs := s.jobs ++ [job n s.next seed]}

section
variable {s : World} {k n child : Nat} {seed : Result} {tail : List Link}

theorem installed {last : Nat} (space : Space last s) (old : n < s.next)
    (status : s.promises (promise n) = some (.settled seed.outcome)) (out : Result) :
    install s n seed out = some (attached s n seed) := by
  have remains : (allocated s).promises (promise n) = some (.settled seed.outcome) := by
    simp [allocated,Promises.State.putStatus,Promises.State.mark,promise_ne (Nat.ne_of_lt old),status]
  unfold install Promises.chain
  rw [allocate space]
  have result := Promises.register_settled (reaction n s.next seed) remains
  cases seed <;> exact result

theorem attached_open (before : Open k tail s) (n : Nat) (seed : Result) :
    Open k tail (attached s n seed) := by
  have ok := allocated_open before
  exact ⟨⟨⟨ok.free.above,ok.free.promises,ok.free.cells⟩,
    PromiseChains.pending_transfer ok.pending (fun _ _ => ⟨rfl,rfl⟩),
    ok.target⟩,ok.unused⟩

theorem child_slot (s : World) (n : Nat) (seed : Result) :
    (attached s n seed).cells s.next = some (promise s.next,false) ∧
    (attached s n seed).promises (promise s.next) = some (.pending []) := by
  simp [attached,allocated,resolver,Promises.State.mark]

def finished (s : World) (k n child : Nat) (seed out : Result) :=
  complete (resolver child) out [] (invoked s [.thenable (promise k) (promise child) 0]
    (fn n seed) seed.outcome)

theorem step (head : s.jobs = [job n child seed,.thenable (promise k) (promise child) 0])
    (unused : s.cells child = some (promise child,false))
    (waiting : s.promises (promise child) = some (.pending [])) (out : Result) :
    one (carry out.outcome) s = some (finished s k n child seed out) := by
  rw [PromiseChains.Finally.handler _ head (selected n seed)]
  exact completes _ _ (s := invoked s _ _ _) (pair := resolver child) unused waiting

theorem finished_frame (frame : Frame k tail s)
    (above : k + tail.length < child) (allocated : child < s.next) (n : Nat)
    (seed out : Result) : Frame k tail (finished s k n child seed out) := by
  refine ⟨⟨frame.free.above,?_,?_⟩,PromiseChains.Finally.transfer frame.pending ?_,?_⟩
  · intro j le
    change s.next ≤ j at le
    simp [finished,complete,invoked,resolver,Promises.State.mark,Promises.State.putStatus,
      Promises.State.record,promise_ne (show j ≠ child by omega),frame.free.promises _ le]
  · intro j le
    change s.next ≤ j at le
    simp [finished,complete,invoked,resolver,Promises.State.mark,Promises.State.putStatus,
      Promises.State.record,show j ≠ child by omega,frame.free.cells _ le]
  · intro j _ le
    have diff : j ≠ child := by omega
    simp [finished,complete,invoked,resolver,Promises.State.mark,Promises.State.putStatus,
      Promises.State.record,promise_ne diff,diff]
  · simp [finished,complete,invoked,resolver,Promises.State.mark,Promises.State.putStatus,
      Promises.State.record,promise_ne (show k ≠ child by omega),frame.target]

theorem finished_status (s : World) (k n child : Nat) (seed out : Result) :
    (finished s k n child seed out).promises (promise child) = some (.settled out.outcome) ∧
    (finished s k n child seed out).jobs = [.thenable (promise k) (promise child) 0] := by
  simp [finished,complete,invoked,resolver,Promises.State.record]

end
end ECMA.PromiseAdoption.Inner
