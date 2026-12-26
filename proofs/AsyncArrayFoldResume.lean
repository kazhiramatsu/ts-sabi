import AsyncArrayFoldPause

/- The element reaction allocates the iterator result, gets its "then"
   property and resolves the wrapper. Only its reaction may resume the
   caller, in the next queue turn. -/
namespace ECMA.AsyncArrayFold
open Objects
open AsyncFunctions (Body Suspension runSegment)

def popped (s : AsyncFunctions.State) (tag : Nat) : AsyncFunctions.State :=
  ({s with world := {s.world with jobs := []}} : AsyncFunctions.State).clear tag

theorem dispatch {host : Promises.Host} {s t : AsyncFunctions.State} {tag : Nat}
    {frame : Suspension} {out : Promises.Outcome}
    (front : s.world.jobs = [.reaction (.resume tag) out])
    (saved : s.suspended tag = some frame) (prior : tag < s.nextTag)
    (cont : runSegment host frame.pair (frame.next out) (popped s tag) = some t) :
    AsyncFunctions.step host s = some (t,none) := by
  simp [AsyncFunctions.step,Promises.step_resume host front,AsyncFunctions.route,
    AsyncFunctions.deliver,_root_.guard,saved,prior]
  exact Option.bind_eq_some_iff.mpr ⟨t,cont,rfl⟩

def boxed (s : AsyncFunctions.State) (w : Ref) (item : Option Int) : AsyncFunctions.State :=
  {s with world := {s.world with heap := put s.world.heap w (result item)}}

def noticed (s : AsyncFunctions.State) (resolver : Promises.Resolver) (w : Ref) :=
  ((s.world.mark resolver true).record (.getThen w)).objects ⟨s.world.heap,.ok (.undef : Val),[]⟩

def delivered (xs : List Int) (s : AsyncFunctions.State) (i rem : Nat) (item : Option Int)
    (k : Val → Body) : AsyncFunctions.State :=
  let w := wrapper xs.length (rem+1)
  let b := boxed (popped (waiting xs s i rem item k) s.nextTag) w item
  let t := noticed b (child s) w
  {b with world := {(t.putStatus s.fresh (.fulfilled (.ref w))).record
    (.settle s.fresh (.ok (.ref w))) with
      jobs := [.reaction (.resume (s.nextTag+1)) (.ok (.ref w))]}}

def continued (xs : List Int) (s : AsyncFunctions.State) (i rem : Nat) (item : Option Int)
    (k : Val → Body) :=
  popped (delivered xs s i rem item k) (s.nextTag+1)

section
variable {xs : List Int} {s t : AsyncFunctions.State} {i rem : Nat}
    {item : Option Int} {k : Val → Body}

theorem box_result (w : Ref) (item : Option Int) :
    runSegment (config xs).host (child s)
      (ForAwait.Adapter.unwrap (config xs) cursor w item.isNone true (.ok (.prim (value item)))) t =
    runSegment (config xs).host (child s) (.ret (.ref w)) (boxed t w item) := by
  have h : ForAwait.Adapter.box w (.prim (value item)) item.isNone t.world.heap =
      some ⟨put t.world.heap w (result item),.ok (.ref w),[]⟩ := rfl
  rw [ForAwait.Adapter.unwrap,ForAwait.performed h]
  simp [ForAwait.changed,boxed]

theorem resolve_wrapper (item : Option Int) (k : Val → Body)
    (ready : Ready xs.length i s) (bound : rem ≤ xs.length) :
    let w := wrapper xs.length (rem+1)
    let b := boxed (popped (waiting xs s i rem item k) s.nextTag) w item
    runSegment (config xs).host (child s) (.ret (.ref w)) b =
      some (delivered xs s i rem item k) := by
  intro w b
  have lo : w < base xs.length := (references (Nat.zero_le _) (Nat.succ_le_succ bound)).2.2
  have smaller : w < s.fresh := Nat.lt_trans lo ready.before
  have unused : b.world.cells (child s).cell = some ((child s).promise,false) := by
    simp [b,boxed,popped,AsyncFunctions.State.clear,waiting,waitingValue,AsyncFunctions.paused,
      AsyncFunctions.primitiveWorld,AsyncFunctions.State.save,Promises.State.putStatus,
      Promises.State.record,Promises.State.mark,observed,ForAwait.changed,opened,child]
  have ordinary : b.world.promises w = none := by
    simp [b,boxed,popped,AsyncFunctions.State.clear,waiting,waitingValue,AsyncFunctions.paused,
      AsyncFunctions.primitiveWorld,AsyncFunctions.State.save,Promises.State.putStatus,
      Promises.State.record,Promises.State.mark,observed,ForAwait.changed,opened,
      Nat.ne_of_lt smaller,Nat.ne_of_lt (Nat.lt_succ_of_lt smaller),ready.below _ lo]
  have atResult : b.world.heap w = ForAwait.Adapter.result (.prim (value item)) item.isNone :=
    put_here _ _ _
  have lookup := missing_then (xs := xs) atResult
  have resolved := Promises.getter_noncallable unused (Nat.ne_of_lt smaller) ordinary lookup rfl
  have pending : (noticed b (child s) w).promises (child s).promise =
      some (.pending [.resume (s.nextTag+1)]) := by
    change (Promises.State.putStatus _ s.fresh _).promises s.fresh = _
    exact Promises.State.putStatus_here _ _ _
  rw [Body.ret,runSegment,AsyncFunctions.exitOutcome,Promises.forward,resolved]
  change Option.bind (Promises.settle _ _ (noticed b (child s) w)) _ = _
  rw [Promises.settle_fifo _ pending]
  rfl

theorem resume_wrapper (item : Option Int) (k : Val → Body)
    (ready : Ready xs.length i s) (bound : rem ≤ xs.length) :
    AsyncFunctions.step (config xs).host (waiting xs s i rem item k) =
      some (delivered xs s i rem item k,none) := by
  refine dispatch (tag := s.nextTag) (frame := childFrame xs s item rem) rfl ?_
    (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) ?_
  · simp [waiting,waitingValue,AsyncFunctions.paused,AsyncFunctions.State.save,
      observed,ForAwait.changed,opened]
  · simp only [childFrame]
    rw [box_result]
    exact resolve_wrapper item k ready bound

theorem resume_parent
    (cont : runSegment (config xs).host (pair xs.length) (k (.ref (wrapper xs.length (rem+1))))
      (continued xs s i rem item k) = some t) :
    AsyncFunctions.step (config xs).host (delivered xs s i rem item k) = some (t,none) := by
  refine dispatch (tag := s.nextTag+1) (frame := parentFrame xs.length k) rfl ?_
    (Nat.lt_succ_self _) cont
  simp [delivered,boxed,popped,AsyncFunctions.State.clear,waiting,waitingValue,
    AsyncFunctions.paused,AsyncFunctions.State.save,observed,ForAwait.changed,opened]

end
end ECMA.AsyncArrayFold
