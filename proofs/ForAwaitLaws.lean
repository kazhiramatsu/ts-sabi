import ForAwait
import AsyncFunctionLaws
import GeneratorDelegateLaws

namespace ECMA.ForAwait
open Objects
open AsyncFunctions (Body runSegment deliver)
open Generators (Exit)
open GeneratorDelegate (Cursor nextKey returnKey valueKey doneKey)

-- The outgoing object heap and events survive abrupt completion.
def changed (s : AsyncFunctions.State) (heap : Heap) (xs : List Objects.Event) : AsyncFunctions.State :=
  {s with world := {s.world with heap, events := s.world.events ++ xs.map Promises.PromiseEvent.object}}

section
variable {cfg : Config} {s t : AsyncFunctions.State} {pair : Promises.Resolver} {h h₁ h₂ h₃ : Heap}
    {a b d : List Objects.Event} {op : Action Val} {k : Val → Body} {out : Promises.Outcome}
    {v done : Val} {err : Abrupt} {x f source : Ref} {c : Cursor} {r : Record} {key : Key}

theorem performed (acted : op s.world.heap = some ⟨h, .ok v, a⟩) :
    runSegment cfg.host pair (.perform op k) s =
      runSegment cfg.host pair (k v) (changed s h a) :=
  AsyncFunctions.effect_order acted

theorem failed (acted : op s.world.heap = some ⟨h, .error err, a⟩) :
    runSegment cfg.host pair (.perform op k) s =
      runSegment cfg.host pair (.raise err) (changed s h a) :=
  AsyncFunctions.effect_order acted

theorem lookup_some (found : GeneratorDelegate.getMethod cfg.protocol x key h =
    some ⟨h₁, .ok (some f), a⟩) :
    lookup cfg x key h = some ⟨h₁, .ok (.ref f), a⟩ := by
  simp [lookup, Bind.bind, bindAction, found, ret]

theorem lookup_none (absent : GeneratorDelegate.getMethod cfg.protocol x key h =
    some ⟨h₁, .ok none, a⟩) :
    lookup cfg x key h = some ⟨h₁, .ok .undef, a⟩ := by
  simp [lookup, Bind.bind, bindAction, absent, ret]

theorem lookup_error (bad : GeneratorDelegate.getMethod cfg.protocol x key h =
    some ⟨h₁, .error err, a⟩) :
    lookup cfg x key h = some ⟨h₁, .error err, a⟩ :=
  bind_error bad _

theorem native_preferred (next : Record → Body)
    (found : GeneratorDelegate.getMethod cfg.protocol source (.sym cfg.asyncSymbol) s.world.heap =
      some ⟨h₁, .ok (some f), a⟩)
    (called : invoke cfg source f h₁ = some ⟨h₂, .ok (.ref x), b⟩)
    (captured : get cfg x nextKey h₂ = some ⟨h₃, .ok v, d⟩) :
    runSegment cfg.host pair (withIterator cfg source next) s =
      runSegment cfg.host pair (next ⟨⟨x,v⟩, false⟩)
        (changed (changed (changed s h₁ a) h₂ b) h₃ d) := by
  rw [withIterator, performed (lookup_some found)]
  simp only [acquire]
  rw [performed (s := changed s h₁ a) called]
  exact performed captured

theorem sync_fallback (next : Record → Body)
    (absent : GeneratorDelegate.getMethod cfg.protocol source (.sym cfg.asyncSymbol) s.world.heap =
      some ⟨h₁, .ok none, a⟩) :
    runSegment cfg.host pair (withIterator cfg source next) s =
      runSegment cfg.host pair (.perform (lookup cfg source (.sym cfg.syncSymbol))
        (acquire cfg source true next)) (changed s h₁ a) := by
  rw [withIterator, performed (lookup_none absent)]
  rfl

theorem method_error (next : Record → Body)
    (bad : GeneratorDelegate.getMethod cfg.protocol source (.sym cfg.asyncSymbol) s.world.heap =
      some ⟨h₁, .error err, a⟩) :
    runSegment cfg.host pair (withIterator cfg source next) s =
      runSegment cfg.host pair (.raise err) (changed s h₁ a) :=
  failed (lookup_error bad)

theorem cached_next (captured : c.nextMethod = .ref f) (callable : cfg.host.callable f = true) :
    callNext cfg c = invoke cfg c.iterator f := by simp [callNext, captured, callable]

theorem next_error (n : Nat) (bad : callNext cfg c s.world.heap = some ⟨h, .error err, a⟩) :
    runSegment cfg.host pair (pull cfg ⟨c,false⟩ n k) s =
      runSegment cfg.host pair (.raise err) (changed s h a) :=
  failed bad

theorem next_wait (n : Nat) (called : callNext cfg c s.world.heap = some ⟨h, .ok v, a⟩) :
    runSegment cfg.host pair (pull cfg ⟨c,false⟩ n k) s =
      runSegment cfg.host pair (.awaiting v k) (changed s h a) :=
  performed called

theorem done_error (finish : Body)
    (bad : get cfg x doneKey s.world.heap = some ⟨h, .error err, a⟩) :
    runSegment cfg.host pair (inspect cfg finish k (.ref x)) s =
      runSegment cfg.host pair (.raise err) (changed s h a) :=
  failed bad

theorem done_stops (finish : Body)
    (read : get cfg x doneKey s.world.heap = some ⟨h, .ok done, a⟩) (yes : done.truth = true) :
    runSegment cfg.host pair (inspect cfg finish k (.ref x)) s =
      runSegment cfg.host pair finish (changed s h a) := by
  rw [inspect, performed read, ite_eq_left yes]

theorem value_error (finish : Body)
    (read : get cfg x doneKey s.world.heap = some ⟨h₁, .ok done, a⟩) (no : done.truth = false)
    (bad : get cfg x valueKey h₁ = some ⟨h₂, .error err, b⟩) :
    runSegment cfg.host pair (inspect cfg finish k (.ref x)) s =
      runSegment cfg.host pair (.raise err) (changed (changed s h₁ a) h₂ b) := by
  rw [inspect, performed read, ite_eq_right (by simp [no])]
  exact failed bad

-- No extra await of a native async iterator's value.
theorem value_received (finish : Body)
    (read : get cfg x doneKey s.world.heap = some ⟨h₁, .ok done, a⟩) (no : done.truth = false)
    (value : get cfg x valueKey h₁ = some ⟨h₂, .ok v, b⟩) :
    runSegment cfg.host pair (inspect cfg finish k (.ref x)) s =
      runSegment cfg.host pair (k v) (changed (changed s h₁ a) h₂ b) := by
  rw [inspect, performed read, ite_eq_right (by simp [no])]
  exact performed value

theorem exhausted (visit : α → Val → Visit α) (finish : α → Body) (acc : α) :
    runSegment cfg.host pair (loop cfg r visit finish 0 acc) s = none := by
  simp [loop, Body.perform, runSegment, unsupported]

theorem binding_error (next : Val → Visit α) (again finish : α → Body)
    (bad : op s.world.heap = some ⟨h, .error err, a⟩) :
    runSegment cfg.host pair ((Visit.bindValue op next).exec cfg r again finish) s =
      runSegment cfg.host pair (close cfg r (.raised err)) (changed s h a) := by
  unfold Visit.bindValue
  rw [Visit.exec, Body.perform, Body.bindExit, AsyncFunctions.effect_order bad]
  rfl

theorem close_throw (saved : Abrupt) (actual : Promises.Outcome) :
    afterClose (.raised saved) actual = .raise saved := by
  cases actual with
  | error => rfl
  | ok v => cases v <;> rfl

theorem close_nonobject (saved : Val) (p : Primitive.Value) :
    afterClose (.returned saved) (.ok (.prim p)) = .raise (.error .typeError) := rfl

theorem close_missing (saved : Exit)
    (absent : GeneratorDelegate.getMethod cfg.protocol c.iterator returnKey s.world.heap =
      some ⟨h, .ok none, a⟩) :
    runSegment cfg.host pair (nativeClose cfg c saved) s =
      runSegment cfg.host pair (.finish saved) (changed s h a) := by
  rw [nativeClose, AsyncFunctions.effect_order (lookup_none absent)]
  rfl

theorem close_getter_error (saved : Exit)
    (bad : GeneratorDelegate.getMethod cfg.protocol c.iterator returnKey s.world.heap =
      some ⟨h, .error err, a⟩) :
    runSegment cfg.host pair (nativeClose cfg c saved) s =
      runSegment cfg.host pair (.finish (failedClose saved err)) (changed s h a) := by
  rw [nativeClose, AsyncFunctions.effect_order (lookup_error bad)]
  rfl

theorem close_call (saved : Exit)
    (found : GeneratorDelegate.getMethod cfg.protocol c.iterator returnKey s.world.heap =
      some ⟨h₁, .ok (some f), a⟩)
    (called : invoke cfg c.iterator f h₁ = some ⟨h₂, out, b⟩) :
    runSegment cfg.host pair (nativeClose cfg c saved) s =
      runSegment cfg.host pair (afterCall saved out) (changed (changed s h₁ a) h₂ b) := by
  rw [nativeClose, AsyncFunctions.effect_order (lookup_some found)]
  exact AsyncFunctions.effect_order (s := changed s h₁ a) (op := invoke cfg c.iterator f)
    (next := afterCall saved) called

theorem close_wait (saved : Exit)
    (found : GeneratorDelegate.getMethod cfg.protocol c.iterator returnKey s.world.heap =
      some ⟨h₁, .ok (some f), a⟩)
    (called : invoke cfg c.iterator f h₁ = some ⟨h₂, .ok v, b⟩)
    (ran : runSegment cfg.host pair (nativeClose cfg c saved) s = some t) :
    t.nextTag = s.nextTag + 1 ∧ t.suspended s.nextTag = some ⟨pair, afterClose saved⟩ := by
  rw [close_call saved found called] at ran
  exact AsyncFunctions.await_suspends (s := changed (changed s h₁ a) h₂ b) ran

theorem rejection_wins {tag : Nat} {saved : Abrupt}
    (valid : tag < s.nextTag) (frame : s.suspended tag = some ⟨pair, afterClose (.raised saved)⟩) :
    deliver cfg.host tag out s = runSegment cfg.host pair (.raise saved) (s.clear tag) := by
  rw [AsyncFunctions.resume_waiting valid frame]
  simp [close_throw]

theorem rejection_overrides_return {tag : Nat} {saved : Val}
    (valid : tag < s.nextTag) (frame : s.suspended tag = some ⟨pair, afterClose (.returned saved)⟩) :
    deliver cfg.host tag (.error err) s = runSegment cfg.host pair (.raise err) (s.clear tag) :=
  AsyncFunctions.resume_waiting valid frame

theorem adapter_awaits {x : Ref} (wrapper : Ref) (onReject : Bool)
    (read : get cfg x doneKey s.world.heap = some ⟨h₁, .ok done, a⟩)
    (value : get cfg x valueKey h₁ = some ⟨h₂, .ok v, b⟩) :
    runSegment cfg.host pair (Adapter.unpack cfg c wrapper onReject (.ref x)) s =
      runSegment cfg.host pair (.wait v (Adapter.unwrap cfg c wrapper done.truth onReject))
        (changed (changed s h₁ a) h₂ b) := by
  rw [Adapter.unpack, performed read]
  exact performed value

theorem adapter_rejected_yield {actual : Except Abrupt Unit} (wrapper : Ref)
    (attempt : GeneratorDelegate.closeAttempt cfg.protocol c s.world.heap = some ⟨h,actual,a⟩) :
    runSegment cfg.host pair (Adapter.unwrap cfg c wrapper false true (.error err)) s =
      runSegment cfg.host pair (.raise err) (changed s h a) :=
  failed (GeneratorDelegate.close_prior_throw attempt err)

theorem adapter_done_rejection (cfg : Config) (c : Cursor) (x : Ref) (e : Abrupt) :
    Adapter.unwrap cfg c x true true (.error e) = .raise e := rfl

theorem adapter_close_rejection (cfg : Config) (c : Cursor) (x : Ref) (d : Bool) (e : Abrupt) :
    Adapter.unwrap cfg c x d false (.error e) = .raise e := by cases d <;> rfl

end
end ECMA.ForAwait
