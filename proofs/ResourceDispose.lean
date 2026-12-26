import Resource

/- DisposeResources for a finite resource stack. Calls may mutate an
   arbitrary state. The async methods considered here either throw
   synchronously or return a settled native promise of undefined. Awaiting
   the promise always takes a job, including on rejection. The fallback
   wraps a synchronous throw in a rejected promise, and discards the
   normal return value, even when that value is a promise reference. -/
namespace ECMA.Resources
open Objects

inductive AsyncResult where
  | thrown (error : Abrupt)
  | settled (error : Option Abrupt)

structure Handlers (α σ : Type) where
  sync : Binding α → σ → σ × Except Abrupt Val
  async : Binding α → σ → σ × AsyncResult

structure Invocation (σ : Type) where
  state : σ
  waits : Bool
  error : Option Abrupt

def raised : Except Abrupt Val → Option Abrupt
  | .ok _ => none
  | .error e => some e

def invoke (handlers : Handlers α σ) (binding : Binding α) (s : σ) : Invocation σ :=
  match binding.kind with
  | .sync | .fallback =>
    let (t,r) := handlers.sync binding s
    ⟨t,binding.kind == .fallback,raised r⟩
  | .async =>
    let (t,r) := handlers.async binding s
    match r with
    | .thrown e => ⟨t,false,some e⟩
    | .settled e => ⟨t,true,e⟩

inductive Event where
  | call (receiver method : Ref) (error : Option Abrupt)
  | wait (error : Option Abrupt)

def Event.called : Event → Option (Ref × Ref)
  | .call p f _ => some (p,f)
  | _ => none

def Event.failure : Event → Option Abrupt
  | .call _ _ error => error
  | _ => none

def Event.awaited : Event → Option (Option Abrupt)
  | .wait error => some error
  | _ => none

def Entry.reference : Entry α → Option (Ref × Ref)
  | .resource binding => some (binding.receiver,binding.method)
  | .empty => none

structure Disposal (σ β : Type) where
  state : σ
  out : Completion β
  events : List Event := []
  needsAwait : Bool := false
  hasAwaited : Bool := false

def Disposal.flush (d : Disposal σ β) : Disposal σ β :=
  if d.needsAwait && !d.hasAwaited then
    {d with needsAwait := false, events := d.events ++ [.wait none]}
  else d

def Disposal.record (d : Disposal σ β) (binding : Binding α) (call : Invocation σ) :
    Disposal σ β :=
  let out := match call.error with
    | some error => fail d.out error
    | none => d.out
  let events := d.events ++ [.call binding.receiver binding.method call.error]
  {d with state := call.state, out
          hasAwaited := d.hasAwaited || call.waits
          events := if call.waits then events ++ [.wait call.error] else events}

def step (handlers : Handlers α σ) (d : Disposal σ β) : Entry α → Disposal σ β
  | .empty => {d with needsAwait := true}
  | .resource binding =>
    let ready := if binding.kind == .sync then d.flush else d
    ready.record binding (invoke handlers binding ready.state)

def loop (handlers : Handlers α σ) (d : Disposal σ β) : Stack α → Disposal σ β
  | [] => d.flush
  | entry :: rest => loop handlers (step handlers d entry) rest

def dispose (handlers : Handlers α σ) (stack : Stack α) (s : σ) (out : Completion β) :=
  loop handlers ⟨s,out,[],false,false⟩ stack

def Acquired.leave (bindings : Acquired α) (handlers : Handlers α σ) (s : σ)
    (body : σ → σ × Completion β) : Disposal σ β :=
  match bindings.failure with
  | some e => dispose handlers bindings.stack s (.error (.single e))
  | none => let (after,out) := body s; dispose handlers bindings.stack after out

section
variable {handlers : Handlers α σ} {binding : Binding α} {d : Disposal σ β} {s t : σ}
    {out : Completion β} {e : Abrupt} {v : Val}

theorem fallback_value (kind : binding.kind = .fallback)
    (done : handlers.sync binding s = (t,.ok v)) :
    invoke handlers binding s = ⟨t,true,none⟩ := by simp [invoke,kind,done,raised]

theorem fallback_error (kind : binding.kind = .fallback)
    (done : handlers.sync binding s = (t,.error e)) :
    invoke handlers binding s = ⟨t,true,some e⟩ := by simp [invoke,kind,done,raised]

theorem sync_error (kind : binding.kind = .sync)
    (done : handlers.sync binding s = (t,.error e)) :
    invoke handlers binding s = ⟨t,false,some e⟩ := by simp [invoke,kind,done,raised]

theorem async_throw (kind : binding.kind = .async)
    (done : handlers.async binding s = (t,.thrown e)) :
    invoke handlers binding s = ⟨t,false,some e⟩ := by simp [invoke,kind,done]

theorem async_reject (kind : binding.kind = .async)
    (done : handlers.async binding s = (t,.settled (some e))) :
    invoke handlers binding s = ⟨t,true,some e⟩ := by simp [invoke,kind,done]

theorem skip_body (handlers : Handlers α σ) (stack : Stack α) (s : σ) (e : Abrupt)
    (body : σ → σ × Completion β) :
    (Acquired.mk stack (some e)).leave handlers s body =
      dispose handlers stack s (β := β) (.error (.single e)) := rfl

theorem empty_pairs (handlers : Handlers α σ) (d : Disposal σ β) (rest : Stack α) :
    loop handlers d (.empty :: .empty :: rest) = loop handlers d (.empty :: rest) := rfl

theorem empty_end (handlers : Handlers α σ) (s : σ) (out : Completion β) :
    dispose handlers [.empty] s out = ⟨s,out,[.wait none],false,false⟩ := rfl

theorem empty_after_wait (already : d.hasAwaited = true) (handlers : Handlers α σ) :
    (loop handlers d [.empty]).events = d.events := by simp [loop,step,Disposal.flush,already]

theorem pending_before_sync (kind : binding.kind = .sync) (need : d.needsAwait = true)
    (early : d.hasAwaited = false) (handlers : Handlers α σ) :
    (step handlers d (.resource binding)).events = d.events ++
      [.wait none,.call binding.receiver binding.method (invoke handlers binding d.state).error] := by
  simp [step,kind,Disposal.flush,need,early,Disposal.record,invoke]

theorem Disposal.flush_calls (d : Disposal σ β) :
    d.flush.events.filterMap Event.called = d.events.filterMap Event.called := by
  rw [flush]
  split <;> simp [Event.called]

theorem Disposal.record_calls (d : Disposal σ β) (binding : Binding α) (call : Invocation σ) :
    (d.record binding call).events.filterMap Event.called =
      d.events.filterMap Event.called ++ [(binding.receiver,binding.method)] := by
  cases h : call.waits <;> simp [record,h,Event.called]

theorem step_calls (handlers : Handlers α σ) (d : Disposal σ β) (entry : Entry α) :
    (step handlers d entry).events.filterMap Event.called =
      d.events.filterMap Event.called ++ (entry.reference).toList := by
  cases entry with
  | empty => simp [step,Entry.reference]
  | resource binding =>
    rw [step,Disposal.record_calls]
    split <;> simp [Entry.reference,Disposal.flush_calls]

theorem loop_calls (handlers : Handlers α σ) (d : Disposal σ β) (stack : Stack α) :
    (loop handlers d stack).events.filterMap Event.called =
      d.events.filterMap Event.called ++ stack.filterMap Entry.reference := by
  induction stack generalizing d with
  | nil => simp [loop,Disposal.flush_calls]
  | cons entry rest ih =>
    rw [loop,ih,step_calls]
    cases entry <;> simp [Entry.reference,List.filterMap_cons]

theorem dispose_order (handlers : Handlers α σ) (registered : Stack α) (s : σ) (out : Completion β) :
    (dispose handlers registered.reverse s out).events.filterMap Event.called =
      (registered.filterMap Entry.reference).reverse := by
  simp [dispose,loop_calls,List.filterMap_reverse]

def Disposal.Accurate (prior : List Abrupt) (d : Disposal σ β) : Prop :=
  errors d.out = (d.events.filterMap Event.failure).reverse ++ prior

theorem Disposal.flush_accurate {prior : List Abrupt} (ok : d.Accurate prior) :
    d.flush.Accurate prior := by
  rw [flush]
  split <;> simp [Accurate,Event.failure,show errors d.out = _ from ok]

theorem Disposal.record_accurate {prior : List Abrupt} (ok : d.Accurate prior)
    (binding : Binding α) (call : Invocation σ) : (d.record binding call).Accurate prior := by
  cases h : call.waits <;> cases result : call.error <;>
    simp [Accurate,record,h,result,Event.failure,errors_fail,show errors d.out = _ from ok]

theorem loop_accurate {prior : List Abrupt} (ok : d.Accurate prior)
    (handlers : Handlers α σ) (stack : Stack α) : (loop handlers d stack).Accurate prior := by
  induction stack generalizing d with
  | nil => exact Disposal.flush_accurate ok
  | cons entry rest ih =>
    rw [loop]
    apply ih
    cases entry with
    | empty => exact ok
    | resource binding =>
      rw [step]
      apply Disposal.record_accurate
      split
      · exact Disposal.flush_accurate ok
      · exact ok

theorem suppressed_order (handlers : Handlers α σ) (stack : Stack α) (s : σ) (out : Completion β) :
    let d := dispose handlers stack s out
    errors d.out = (d.events.filterMap Event.failure).reverse ++ errors out :=
  loop_accurate (d := ⟨s,out,[],false,false⟩) rfl handlers stack

end
end ECMA.Resources
