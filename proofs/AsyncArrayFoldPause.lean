import AsyncArrayFold

/- A single sync next() and the two suspensions it triggers. The caller
   subscribes to a pending wrapper before the element job runs. -/
namespace ECMA.AsyncArrayFold
open Objects
open AsyncFunctions (Body Suspension runSegment)

structure Ready (n i : Nat) (s : AsyncFunctions.State) : Prop extends
    AsyncFunctions.Ready (pair n) s where
  below : ∀ p, p < base n → s.world.promises p = none
  position : index s.world.heap = some i

def child (s : AsyncFunctions.State) : Promises.Resolver := ⟨s.fresh,s.world.next⟩

def opened (s : AsyncFunctions.State) : AsyncFunctions.State :=
  {s with world := {(s.world.putStatus s.fresh (.pending [])).mark (child s) false with
    next := s.world.next + 1}, fresh := s.fresh + 1}

def observed (s : AsyncFunctions.State) (i : Nat) (item : Option Int) :=
  ForAwait.changed (opened s) (pulled s.world.heap i item) [.call 21 (.ref 11) []]

def childFrame (xs : List Int) (s : AsyncFunctions.State) (item : Option Int) (rem : Nat) :
    Suspension :=
  ⟨child s, ForAwait.Adapter.unwrap (config xs) cursor (wrapper xs.length (rem+1)) item.isNone true⟩

def waitingValue (xs : List Int) (s : AsyncFunctions.State) (i rem : Nat) (item : Option Int) :=
  AsyncFunctions.paused (observed s i item) (value item) (childFrame xs s item rem)

def parentFrame (n : Nat) (k : Val → Body) : Suspension := ⟨pair n, Body.continueWith k⟩

def waiting (xs : List Int) (s : AsyncFunctions.State) (i rem : Nat) (item : Option Int)
    (k : Val → Body) : AsyncFunctions.State :=
  let t := waitingValue xs s i rem item
  t.save (parentFrame xs.length k) (t.world.putStatus s.fresh (.pending [.resume (s.nextTag+1)]))

section
variable {xs : List Int} {s : AsyncFunctions.State} {n i : Nat} {item : Option Int}

theorem open_wrapper (ready : Ready n i s) :
    AsyncFunctions.allocate s = some (child s, opened s) := by
  simp [AsyncFunctions.allocate, Promises.create, Promises.issue, opened, child,
    Promises.State.putStatus, ready.refs _ .refl, ready.cells _ .refl, _root_.guard]

theorem ready_wrapper (ready : Ready n i s) (item : Option Int) :
    AsyncFunctions.Ready (child s) (observed s i item) := by
  refine ⟨?_, ?_, Nat.lt_succ_self _, Nat.lt_succ_self _, ?_, ?_, ready.tags, ready.idle⟩
  · simp [observed,ForAwait.changed,opened,child,Promises.State.mark]
  · simp [observed,ForAwait.changed,opened]
  · intro p hp
    change s.fresh + 1 ≤ p at hp
    simp [observed,ForAwait.changed,opened,Promises.State.mark,Promises.State.putStatus,
      Nat.ne_of_gt hp,ready.refs _ (Nat.le_of_lt hp)]
  · intro k hk
    change s.world.next + 1 ≤ k at hk
    simp [observed,ForAwait.changed,opened,child,Promises.State.mark,Promises.State.putStatus,
      Nat.ne_of_gt hk,ready.cells _ (Nat.le_of_lt hk)]

theorem wait_value (rem : Nat) (ready : Ready xs.length i s) (found : xs[i]? = item) :
    runSegment (config xs).host (child s) (ForAwait.Adapter.pull (config xs) cursor rem)
      (opened s) = some (waitingValue xs s i rem item) := by
  have getNext := read_next (h := (opened s).world.heap) ready.position found
  have resultHere : (observed s i item).world.heap (raw i) =
      ForAwait.Adapter.result (.prim (value item)) item.isNone := put_here _ _ _
  rw [ForAwait.Adapter.pull,ForAwait.performed getNext,ForAwait.Adapter.unpack]
  change runSegment _ _ _ (observed s i item) = _
  rw [ForAwait.performed (read_done (xs := xs) resultHere),unchanged,
      ForAwait.performed (read_value (xs := xs) resultHere),unchanged]
  exact AsyncFunctions.wait_primitive _ _ _ (ready_wrapper ready item)

theorem wait_parent (rem : Nat) (item : Option Int) (k : Val → Body)
    (ready : Ready xs.length i s) :
    runSegment (config xs).host (pair xs.length) (.awaiting (.ref s.fresh) k)
      (waitingValue xs s i rem item) = some (waiting xs s i rem item k) := by
  let t := waitingValue xs s i rem item
  have pending : t.world.promises s.fresh = some (.pending []) := by
    simp [t,waitingValue,AsyncFunctions.paused,AsyncFunctions.primitiveWorld,
      AsyncFunctions.State.save,observed,ForAwait.changed,opened,Promises.State.record,
      Promises.State.putStatus,Promises.State.mark]
  have vacant : t.suspended t.nextTag = none := by
    change (if s.nextTag+1 = s.nextTag then some (childFrame xs s item rem)
      else s.suspended (s.nextTag+1)) = none
    simp [ready.tags _ (Nat.le_succ _)]
  have reuse := Promises.native_reuse (config xs).host t.fresh t.world s.fresh (by simp [pending])
  change runSegment _ _ _ t = _
  simp [runSegment,Body.awaiting,AsyncFunctions.suspend,_root_.guard,vacant,reuse,
    Promises.subscribe_pending _ pending]
  rfl

theorem pull_pauses (rem : Nat) (k : Val → Body)
    (ready : Ready xs.length i s) (found : xs[i]? = item) :
    runSegment (config xs).host (pair xs.length) (ForAwait.pull (config xs) record rem k) s =
      some (waiting xs s i rem item k) := by
  change runSegment _ _ (.spawn (ForAwait.Adapter.pull (config xs) cursor rem)
    (fun p => .awaiting p k)) _ = _
  rw [AsyncFunctions.spawn_order (open_wrapper ready) (wait_value rem ready found)]
  exact wait_parent _ _ _ ready

end
end ECMA.AsyncArrayFold
