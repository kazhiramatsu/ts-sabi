import ObjectProxyVisibility
import ObjectReceiver

/- A caller may try to prevent extensions, inspect membership, delete
   and inspect membership again. Each try/catch preserves the reached
   heap, including changes made by a trap reporting failure. The final
   observation distinguishes own keys from prototype lookup. -/
namespace ECMA.Objects.Visibility
open Classes (key)
open Locals (noHooks)

structure Effect where
  mutate : Bool
  answer : Bool
  deriving DecidableEq

structure Policy where
  prevent : Option Effect
  has : Option Bool
  delete : Option Effect
  deriving DecidableEq

structure Plan where
  ownValue : Int
  inherited : Option Int
  configurable : Bool
  policy : Policy

structure State where
  extensible : Bool
  own : Bool
  deriving DecidableEq

def start : State := ⟨true,true⟩
def target := Val.ref 2
def handler := Val.ref 4
def wrapper := Val.ref 5
def proxy := Proxy.live 2 4

private def method (fn : Ref) : Descriptor := ⟨.data (.ref fn) true, true, true⟩

def Policy.handler (p : Policy) : Obj :=
  let a := if p.prevent.isSome then [(Proxy.preventKey, method 6)] else []
  let b := if p.has.isSome then [(Proxy.hasKey, method 7)] else []
  let c := if p.delete.isSome then [(Proxy.deleteKey, method 8)] else []
  {proto := some 0, props := a ++ b ++ c}

def Policy.hooks (p : Policy) : Hooks
  | 6, _, [.ref t] => do
    let some effect := p.prevent | unsupported
    if effect.mutate then
      let _ ← objectPreventExtensions ordinaryPreventExtensions (.ref t)
    ret (.bool effect.answer)
  | 7, _, [.ref _, _] => do
    let some answer := p.has | unsupported
    ret (.bool answer)
  | 8, _, [.ref t, k] => do
    let some effect := p.delete | unsupported
    let some name := Proxy.asKey k | typeError
    if effect.mutate then
      let _ ← Delete.Method.reflect.invoke t name
    ret (.bool effect.answer)
  | _, _, _ => unsupported

def Policy.dispatch (p : Policy) := Proxy.ordinary p.hooks (fun f => 6 ≤ f && f ≤ 8) 2

-- Reserve the fresh handler and proxy, and the optional fresh parent.
-- The target is created empty, reparented if requested, and only then
-- does Object.defineProperty install the own descriptor.
def Plan.base (p : Plan) (s : Heap) : Heap :=
  let t := match p.inherited with
    | none => s
    | some n => put s 3 (Locals.cell (some n))
  put (put t 4 p.policy.handler) 5 {}

def Plan.proto (p : Plan) := if p.inherited.isSome then some 3 else some 0

def Plan.obj (p : Plan) (w : State) : Obj :=
  {proto := p.proto, extensible := w.extensible, props := if w.own then
    [(key, ⟨.data (.big p.ownValue) false, false, p.configurable⟩)] else []}

def Plan.world (p : Plan) (s : Heap) (w : State) := put (p.base s) 2 (p.obj w)

def Plan.patch (p : Plan) : Define.Patch :=
  {value := some (.big p.ownValue), configurable := some p.configurable}

def Plan.fresh (p : Plan) (s : Heap) := put (p.base s) 2 {proto := some 0}
def Plan.ready (p : Plan) (s : Heap) := put (p.base s) 2 {proto := p.proto}

def Plan.attach (p : Plan) : Action Val :=
  if p.inherited.isSome then objectSetPrototypeOf 2 2 (some 3) else ret target

def Plan.build (p : Plan) : Action Val := fun s =>
  (do
    let _ ← p.attach
    Define.Method.object.invoke 2 key p.patch) (p.fresh s)

def Plan.initLog (p : Plan) : List Event :=
  let log := if p.inherited.isSome then [Event.prototype 2 (some 3)] else []
  log ++ [.define 2 key (.big p.ownValue)]

variable {s : Heap}

private theorem overwrite (s : Heap) (a b : Obj) :
    put (put s 2 a) 2 b = put s 2 b := by
  funext y
  by_cases eq : y = 2 <;> simp [eq]

theorem Plan.root (p : Plan) (ok : Locals.Realm s) (w : State) : p.world s w 0 = {} := by
  unfold world base
  cases p.inherited <;> exact ok

private theorem Plan.attached (p : Plan) (ok : Locals.Realm s) :
    p.attach (p.fresh s) = some ⟨p.ready s, .ok target,
      if p.inherited.isSome then [.prototype 2 (some 3)] else []⟩ := by
  cases h : p.inherited with
  | none => simp [attach, fresh, ready, proto, h, ret]
  | some n =>
    have safe : safeParent (p.fresh s) 2 2 (some 3) = some true := by
      unfold Locals.Realm at ok
      simp [safeParent, fresh, base, h, Locals.cell, ok]
    have set := parent_changed (s := p.fresh s) (x := 2) (p := some 3)
      (show some (0 : Ref) ≠ some 3 by decide) (by rfl) safe
    have eq : reparent (p.fresh s) 2 (some 3) = p.ready s := by
      simp [reparent, fresh, ready, proto, h, overwrite]
    rw [eq] at set
    simp [attach, h, objectSetPrototypeOf, requireSet, Bind.bind, bindAction, set, ret, target]

theorem Plan.built (p : Plan) (ok : Locals.Realm s) :
    p.build s = some ⟨p.world s start, .ok target, p.initLog⟩ := by
  have allowed : Define.Accepts (p.ready s 2) key p.patch := by
    rw [Define.absent_iff (by rfl)]
    exact ⟨rfl, rfl⟩
  have created := Define.succeeded (x := 2) (s := p.ready s) .object allowed
  unfold build initLog
  apply bind_ok (p.attached ok)
  simp [Define.install, ready, overwrite] at created
  exact created

private theorem Plan.lookup (p : Plan) (ok : Locals.Realm s) (w : State)
    (k : Key) (f : Ref) (active : Bool)
    (allowed : p.policy.dispatch.callable f = true)
    (found : p.policy.handler.own k = if active then some (method f) else none) :
    Proxy.method p.policy.dispatch 4 k (p.world s w) =
      some ⟨p.world s w, .ok (if active then some f else none), []⟩ := by
  have hd : p.world s w 4 = p.policy.handler := rfl
  cases active
  · apply Proxy.method_missing (v := .undef) _ (Or.inl rfl)
    have resolution : Resolves (p.world s w) k 4 2 none := by
      apply Resolves.parent (y := 0) (by rw [hd]; exact found) (by rfl)
      exact .missing (by rw [p.root ok]; rfl) (by rw [p.root ok])
    exact resolution.get 0
  · apply Proxy.method_callable _ allowed
    have resolution : Resolves (p.world s w) k 4 1 (some (method f)) := .own (by rw [hd]; exact found)
    exact resolution.get 1

private theorem Plan.prevent_lookup (p : Plan) (ok : Locals.Realm s) (w : State) :
    Proxy.method p.policy.dispatch 4 Proxy.preventKey (p.world s w) =
      some ⟨p.world s w, .ok (if p.policy.prevent.isSome then some 6 else none), []⟩ := by
  apply p.lookup ok w Proxy.preventKey 6 _ (by rfl)
  unfold Policy.handler
  split <;> split <;> split <;> rfl'

private theorem Plan.has_lookup (p : Plan) (ok : Locals.Realm s) (w : State) :
    Proxy.method p.policy.dispatch 4 Proxy.hasKey (p.world s w) =
      some ⟨p.world s w, .ok (if p.policy.has.isSome then some 7 else none), []⟩ := by
  apply p.lookup ok w Proxy.hasKey 7 _ (by rfl)
  unfold Policy.handler
  split <;> split <;> split <;> rfl'

private theorem Plan.delete_lookup (p : Plan) (ok : Locals.Realm s) (w : State) :
    Proxy.method p.policy.dispatch 4 Proxy.deleteKey (p.world s w) =
      some ⟨p.world s w, .ok (if p.policy.delete.isSome then some 8 else none), []⟩ := by
  apply p.lookup ok w Proxy.deleteKey 8 _ (by rfl)
  unfold Policy.handler
  split <;> split <;> split <;> rfl'

def Policy.close (p : Policy) (request : Bool) : State :=
  ⟨!(request && ((p.prevent.map Effect.mutate).getD true)), true⟩

def Policy.preventStatus (p : Policy) : Except Abrupt Bool :=
  match p.prevent with
  | none => .ok true
  | some e => if e.answer && !e.mutate then .error (.error .typeError) else .ok e.answer

def Policy.preventLog (p : Policy) : List Event :=
  if p.prevent.isSome then [.call 6 (.ref 4) [target]] else []

private theorem Plan.closed (p : Plan) (s : Heap) :
    stopExtensions (p.world s start) 2 = p.world s ⟨false,true⟩ := by
  simp [stopExtensions, world, overwrite]
  rfl

theorem Plan.prevented (p : Plan) (ok : Locals.Realm s) :
    proxy.preventExtensions p.policy.dispatch (p.world s start) =
      some ⟨p.world s (p.policy.close true), p.policy.preventStatus, p.policy.preventLog⟩ := by
  have lookup := p.prevent_lookup ok start
  cases h : p.policy.prevent with
  | none =>
    simp only [h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at lookup
    have forwarded := Proxy.forward_prevent (target := 2) lookup
    rw [p.closed] at forwarded
    simpa [Policy.close, Policy.preventStatus, Policy.preventLog, h, proxy] using forwarded
  | some e =>
    simp only [h, Option.isSome_some, ↓reduceIte] at lookup
    have action : p.policy.dispatch.hooks 6 handler [target] (p.world s start) =
        some ⟨p.world s (p.policy.close true), .ok (.bool e.answer), []⟩ := by
      simp only [Policy.dispatch, Proxy.ordinary, handler, target, Policy.hooks, h, Policy.close]
      cases e with
      | mk mutate answer =>
        cases mutate
        · rfl
        · change some (Finish.mk (stopExtensions (p.world s start) 2) (.ok (Val.bool answer)) []) = _
          rw [p.closed]
          rfl
    have checked := Proxy.trapped_prevent (target := 2) lookup action
    have eq : Proxy.preventResult (p.world s (p.policy.close true) 2) (.bool e.answer) =
        p.policy.preventStatus := by
      rw [Policy.preventStatus, Policy.close, h]
      cases e with
      | mk mutate answer => cases mutate <;> cases answer <;> rfl'
    rw [eq] at checked
    simpa only [Policy.preventLog, h, Option.isSome_some, ↓reduceIte,
      List.nil_append, proxy, handler, target] using checked

def Plan.hasStatus (p : Plan) (w : State) : Except Abrupt Bool :=
  match p.policy.has with
  | none => .ok (w.own || p.inherited.isSome)
  | some true => .ok true
  | some false =>
    if w.own && !(p.configurable && w.extensible) then .error (.error .typeError) else .ok false

def Policy.hasLog (p : Policy) : List Event :=
  if p.has.isSome then [.call 7 (.ref 4) [target, key.value]] else []

private theorem Plan.found (p : Plan) (ok : Locals.Realm s) (w : State) :
    hasAlong (p.world s w) key 3 (some 2) = some (w.own || p.inherited.isSome) := by
  have root := p.root ok w
  have here : p.world s w 2 = p.obj w := rfl
  cases h : p.inherited with
  | none =>
    cases own : w.own <;> simp [hasAlong, here, obj, own, proto, h, root, Obj.own]
  | some x =>
    have parent : p.world s w 3 = Locals.cell (some x) := by simp [world, base, h]
    cases own : w.own <;> simp [hasAlong, here, obj, own, proto, h, parent, Locals.cell, Obj.own]

theorem Plan.has (p : Plan) (ok : Locals.Realm s) (w : State) :
    proxy.has p.policy.dispatch 3 key (p.world s w) =
      some ⟨p.world s w, p.hasStatus w, p.policy.hasLog⟩ := by
  have lookup := p.has_lookup ok w
  cases h : p.policy.has with
  | none =>
    simp only [h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at lookup
    have forwarded := Proxy.forward_has lookup (inOperator_hit (p.found ok w)).1
    simpa [Policy.hasLog, hasStatus, h, proxy] using forwarded
  | some b =>
    simp only [h, Option.isSome_some, ↓reduceIte] at lookup
    have body : p.policy.dispatch.hooks 7 handler [target, key.value] (p.world s w) =
        some ⟨p.world s w, .ok (.bool b), []⟩ := by
      simp [Policy.dispatch, Proxy.ordinary, Policy.hooks, target, h, ret]
    have checked := Proxy.trapped_has (fuel := 3) (target := 2) (key := key) lookup body
    have eq : Proxy.hasResult (p.world s w 2) key (.bool b) = p.hasStatus w := by
      simp only [world, put_here, hasStatus, h, Proxy.hasResult, Proxy.canHide, obj, Obj.own]
      cases b <;> cases w.own <;> cases w.extensible <;> cases p.configurable <;> rfl'
    rw [eq] at checked
    simpa only [Policy.hasLog, h, Option.isSome_some, ↓reduceIte,
      List.nil_append, proxy, handler, target] using checked

def Plan.erased (p : Plan) (w : State) : State :=
  ⟨w.extensible, w.own && !p.configurable⟩

def Plan.eraseLog (p : Plan) (w : State) : List Event :=
  if w.own && p.configurable then [.delete 2 key] else []

theorem Plan.ordinary_delete (p : Plan) (s : Heap) (w : State) :
    ordinaryDelete 2 key (p.world s w) =
      some ⟨p.world s (p.erased w), .ok (!w.own || p.configurable), p.eraseLog w⟩ := by
  cases a : w.own <;> cases b : p.configurable <;>
    simp [ordinaryDelete, Bind.bind, bindAction, current, Obj.own, obj, a, b, commit,
      eraseLog, erased, world, overwrite, ret, pure, Obj.remove]
  all_goals rfl'

def Plan.after (p : Plan) (w : State) :=
  if (p.policy.delete.map Effect.mutate).getD true then p.erased w else w

def Plan.deleteStatus (p : Plan) (w : State) : Except Abrupt Bool :=
  match p.policy.delete with
  | none => .ok (!w.own || p.configurable)
  | some effect =>
    if effect.answer && (p.after w).own && !(p.configurable && w.extensible) then
      .error (.error .typeError)
    else .ok effect.answer

def Plan.deleteLog (p : Plan) (w : State) : List Event :=
  match p.policy.delete with
  | none => p.eraseLog w
  | some effect => .call 8 handler [target, key.value] :: (if effect.mutate then p.eraseLog w else [])

private theorem Plan.trap_delete (p : Plan) (s : Heap) (w : State) (e : Effect)
    (on : p.policy.delete = some e) :
    p.policy.dispatch.hooks 8 handler [target, key.value] (p.world s w) =
      some ⟨p.world s (p.after w), .ok (.bool e.answer), if e.mutate then p.eraseLog w else []⟩ := by
  simp only [Policy.dispatch, Proxy.ordinary, Policy.hooks, handler, target, on, after]
  have asKey : Proxy.asKey key.value = some key := rfl
  cases e with
  | mk mutate answer =>
    cases mutate <;>
      simp [asKey, Delete.Method.invoke, Bind.bind, bindAction, p.ordinary_delete s w, ret]

theorem Plan.deleted (p : Plan) (ok : Locals.Realm s) (w : State) :
    proxy.deleteProperty p.policy.dispatch key (p.world s w) =
      some ⟨p.world s (p.after w), p.deleteStatus w, p.deleteLog w⟩ := by
  have lookup := p.delete_lookup ok w
  cases h : p.policy.delete with
  | none =>
    simp only [h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at lookup
    have forwarded := Proxy.forward_delete lookup (p.ordinary_delete s w)
    simpa [after, deleteStatus, deleteLog, h, proxy] using forwarded
  | some e =>
    simp only [h, Option.isSome_some, ↓reduceIte] at lookup
    have checked := Proxy.trapped_delete (key := key) (target := 2) lookup (p.trap_delete s w e h)
    have eq : Proxy.deleteResult (p.world s (p.after w) 2) key (.bool e.answer) =
        p.deleteStatus w := by
      have ext : (p.after w).extensible = w.extensible := by
        unfold after erased
        split <;> rfl
      simp only [world, put_here, deleteStatus, h, Proxy.deleteResult, Proxy.canHide, obj, Obj.own, ext]
      cases e.answer <;> cases (p.after w).own <;> cases w.extensible <;> cases p.configurable <;> rfl'
    rw [eq] at checked
    simpa only [deleteLog, h, List.nil_append, proxy, handler, target] using checked

-- Capture a successful Boolean in the corresponding local. A caught
-- error stores undefined, without undoing the heap or call trace.
def status (strict : Bool) : Except Abrupt Bool → Option Bool
  | .error _ => none
  | .ok b => if strict && !b then none else some b

def boolValue (b : Option Bool) := (b.map Val.bool).getD .undef
def bigValue (n : Option Int) := (n.map Val.big).getD .undef

private theorem recovered {s t : Heap} {op : Action Bool} {r : Except Abrupt Bool}
    {events : List Event} (ran : op s = some ⟨t, r, events⟩) (strict : Bool) :
    Receiver.recover (Objects.deleteStatus strict op) s =
      some ⟨t, .ok (boolValue (status strict r)), events⟩ := by
  simp only [Receiver.recover, delete_caller ran]
  cases r with
  | error => cases strict <;> rfl
  | ok b => cases b <;> cases strict <;> rfl

def Plan.stop (p : Plan) (request strict : Bool) : Action Val := do
  if !request then return .undef
  let prevent := fun _ => proxy.preventExtensions p.policy.dispatch
  if strict then
    let _ ← objectPreventExtensions prevent wrapper
    ret (.bool true)
  else reflectPreventExtensions prevent wrapper

def Policy.stopped (p : Policy) (request strict : Bool) :=
  if request then status strict p.preventStatus else none

theorem Plan.stopped (p : Plan) (ok : Locals.Realm s) (request strict : Bool) :
    Receiver.recover (p.stop request strict) (p.world s start) =
      some ⟨p.world s (p.policy.close request), .ok (boolValue (p.policy.stopped request strict)),
        if request then p.policy.preventLog else []⟩ := by
  cases request with
  | false => rfl
  | true =>
    cases strict <;>
      simp [Receiver.recover, stop, objectPreventExtensions, reflectPreventExtensions, wrapper,
        requireSet, SetResult.reflect, Bind.bind, bindAction, p.prevented ok, Policy.stopped]
    all_goals
      cases p.policy.preventStatus with
      | error => rfl
      | ok b => cases b <;> simp [ret, typeError, abrupt, status, boolValue]

def Plan.inspect (p : Plan) : Action Val :=
  Receiver.recover (SetResult.reflect (proxy.has p.policy.dispatch 3 key))

def Plan.remove (p : Plan) (strict : Bool) : Action Val :=
  Receiver.recover (Objects.deleteStatus strict (proxy.deleteProperty p.policy.dispatch key))

theorem Plan.inspected (p : Plan) (ok : Locals.Realm s) (w : State) :
    p.inspect (p.world s w) =
      some ⟨p.world s w, .ok (boolValue (status false (p.hasStatus w))), p.policy.hasLog⟩ :=
  recovered (p.has ok w) false

theorem Plan.removed (p : Plan) (ok : Locals.Realm s) (w : State) (strict : Bool) :
    p.remove strict (p.world s w) =
      some ⟨p.world s (p.after w), .ok (boolValue (status strict (p.deleteStatus w))),
        p.deleteLog w⟩ :=
  recovered (p.deleted ok w) strict

def Plan.value (p : Plan) (w : State) := if w.own then some p.ownValue else p.inherited

theorem Plan.read (p : Plan) (ok : Locals.Realm s) (w : State) :
    ordinaryGet noHooks 3 2 key target (p.world s w) =
      some ⟨p.world s w, .ok (bigValue (p.value w)), []⟩ := by
  have here : p.world s w 2 = p.obj w := rfl
  cases h : p.inherited with
  | none =>
    cases own : w.own <;>
      simp [ordinaryGet, Bind.bind, bindAction, current, here, obj, own, proto, h,
        p.root ok, Obj.own, ret, value, bigValue]
  | some x =>
    have parent : p.world s w 3 = Locals.cell (some x) := by simp [world, base, h]
    cases own : w.own <;>
      simp [ordinaryGet, Bind.bind, bindAction, current, here, obj, own, proto, h,
        parent, Locals.cell, Obj.own, ret, value, bigValue]

def stoppedKey : Key := .str [115,116,111,112,112,101,100]
def beforeKey : Key := .str [98,101,102,111,114,101]
def removedKey : Key := .str [114,101,109,111,118,101,100]
def afterKey : Key := .str [97,102,116,101,114]
def ownKey : Key := .str [111,119,110]
def extensibleKey : Key := .str [101,120,116,101,110,115,105,98,108,101]

private def data (v : Val) : Descriptor := ⟨.data v true, true, true⟩

def output (stopped before removed after : Val) (own extensible : Bool) (value : Val) : Obj :=
  {proto := some 0, props := [(stoppedKey, data stopped), (beforeKey, data before),
    (removedKey, data removed), (afterKey, data after), (ownKey, data (.bool own)),
    (extensibleKey, data (.bool extensible)), (key, data value)]}

def Plan.body (p : Plan) (request strict : Bool) : Action Ref := do
  let stopped ← Receiver.recover (p.stop request strict)
  let before ← p.inspect
  let removed ← p.remove strict
  let after ← p.inspect
  let t ← current
  let own := ((t 2).own key).isSome
  let extensible := (t 2).extensible
  let value ← ordinaryGet noHooks 3 2 key target
  fun u => some ⟨put u 9 (output stopped before removed after own extensible value), .ok 9, []⟩

def Plan.result (p : Plan) (request strict : Bool) :=
  let w := p.policy.close request
  let t := p.after w
  output (boolValue (p.policy.stopped request strict)) (boolValue (status false (p.hasStatus w)))
    (boolValue (status strict (p.deleteStatus w))) (boolValue (status false (p.hasStatus t)))
    t.own t.extensible (bigValue (p.value t))

def Plan.log (p : Plan) (request : Bool) :=
  (if request then p.policy.preventLog else []) ++ p.policy.hasLog ++
    p.deleteLog (p.policy.close request) ++ p.policy.hasLog

def Plan.final (p : Plan) (s : Heap) (request strict : Bool) :=
  put (p.world s (p.after (p.policy.close request))) 9 (p.result request strict)

theorem Plan.body_executed (p : Plan) (ok : Locals.Realm s) (request strict : Bool) :
    p.body request strict (p.world s start) =
      some ⟨p.final s request strict, .ok 9, p.log request⟩ := by
  have own (w : State) : ((p.world s w 2).own key).isSome = w.own := by
    cases w with
    | mk _ o => cases o <;> rfl'
  have ext (w : State) : (p.world s w 2).extensible = w.extensible := rfl
  simp [body, Bind.bind, bindAction, current, p.stopped ok, p.inspected ok, p.removed ok,
    p.read ok, own, ext, final, result, log]

def Plan.invoke (p : Plan) (request strict : Bool) : Action Ref := do
  let _ ← p.build
  p.body request strict

def Plan.outcome (p : Plan) (s : Heap) (request strict : Bool) : Finish Ref :=
  ⟨p.final s request strict, .ok 9, p.initLog ++ p.log request⟩

theorem Plan.invoked (p : Plan) (ok : Locals.Realm s) (request strict : Bool) :
    p.invoke request strict s = some (p.outcome s request strict) :=
  bind_ok (p.built ok) (p.body_executed ok request strict)

def Frame (s t : Heap) := ∀ r : Ref, r ∉ [2,3,4,5,9] → t r = s r

theorem Plan.frame (p : Plan) (s : Heap) (request strict : Bool) :
    Frame s (p.outcome s request strict).heap := by
  intro r untouched
  simp at untouched
  simp [outcome, final, world, base, untouched]
  cases p.inherited <;> simp [untouched]

-- The closed target initially cannot hide a configurable own key.
-- Deletion really removes it. The trap can subsequently hide even an
-- inherited key, while ordinary value lookup still finds the parent.
theorem Plan.hidden_after_delete (value inherited : Int) (strict : Bool) :
    let p : Plan := ⟨value, some inherited, true, ⟨none, some false, some ⟨true,false⟩⟩⟩
    let w := p.policy.close true
    let t := p.after w
    p.hasStatus w = .error (.error .typeError) ∧
    status strict (p.deleteStatus w) = (if strict then none else some false) ∧
    p.hasStatus t = .ok false ∧ t.own = false ∧ t.extensible = false ∧
    p.value t = some inherited := by
  cases strict <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end ECMA.Objects.Visibility
