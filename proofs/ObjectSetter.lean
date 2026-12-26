import ObjectSetResult
import ObjectReceiver

/- A setter closes over a fresh audit object. It updates that object
   before trying the private assignment. The ordinary assignment to
   the audit object cannot re-enter the proxy. Only the inherited
   accessor path of ordinarySet is used with a proxy receiver. -/
namespace ECMA.Objects.Setter
open Classes (key realm)
open Locals (noHooks cell)
open Factory (refs proto getter instanceObj)
open Receiver (target proxy wrapper)

-- References 2–5 are class and method objects, 7 the target, 8 the
-- handler, 9 the proxy, 10 its trap, 11 the lexical audit object,
-- and 12 the result. Locations 0 and 1 are the realm prototypes.
def audit := Val.ref 11

structure Args where
  initial : Int
  next : Int
  start : Int
  bump : Int
  transform : Locals.Expr
  route : Option Bool
  report : Option Bool

def Args.count (a : Args) := a.start + a.bump
def Args.written (a : Args) := a.transform.eval a.next 0
def Args.forward (a : Args) := a.route.getD true
def Args.final (a : Args) := if a.forward then a.initial else a.written
def Args.status (a : Args) : Except Abrupt Bool :=
  if a.forward then .error (.error .typeError) else .ok (a.report.getD true)

def Args.handler (a : Args) : Obj :=
  {proto := some 0,
   props := if a.route.isSome then [(Proxy.setKey, ⟨.data (.ref 10) true, true, true⟩)] else []}

def Args.before (a : Args) (s : Heap) :=
  let t := put s 11 (cell (some a.start))
  Classes.install (linkClass t realm (refs 0) .base) (proto 0) (getter 0) 5

def Args.wrap (a : Args) (s : Heap) := put (put s 8 a.handler) 9 {}
def Args.world (a : Args) (s : Heap) := a.wrap (put (a.before s) 7 (instanceObj 0 a.initial))
def Args.recorded (a : Args) (s : Heap) := put (a.world s) 11 (cell (some a.count))

def Args.after (a : Args) (s : Heap) :=
  if a.forward then a.recorded s else put (a.recorded s) 7 (instanceObj 0 a.written)

def Args.methods (a : Args) : Hooks
  | 4, self, [] => privateGet noHooks self 0
  | 5, self, [.prim (.big v)] => do
    let .prim (.big n) ← ordinaryGet noHooks 1 11 key audit | typeError
    requireSet (ordinarySet noHooks 1 11 key (.big (n + a.bump)) audit)
    privateSet noHooks self 0 (.big (a.transform.eval v 0))
    ret .undef
  | _, _, _ => unsupported

def Args.hooks (a : Args) : Hooks
  | 10, _, [.ref t, k, value, receiver] => do
    let some name := Proxy.asKey k | typeError
    let ok ← ordinarySet a.methods 2 t name value (if a.forward then receiver else .ref t)
    ret (.bool (a.report.getD ok))
  | fn, self, args => a.methods fn self args

def Args.dispatch (a : Args) := Proxy.ordinary a.hooks (· == 10) 2

def Args.write (a : Args) := proxy.set a.dispatch key (.big a.next) wrapper

def Args.setterLog (a : Args) : List Event :=
  let self := if a.forward then wrapper else target
  let changes := if a.forward then [] else [.privateSet 7 0 (.big a.written)]
  [.call 5 self [.big a.next], .define 11 key (.big a.count)] ++ changes

def Args.writeLog (a : Args) : List Event :=
  if a.route.isSome then
    .call 10 (.ref 8) [target, key.value, .big a.next, wrapper] :: a.setterLog
  else a.setterLog

variable {s : Heap}

-- Even when the private brand fails, the counter has already changed.
theorem Args.forwarded (a : Args) (s : Heap) (forward : a.forward = true) :
    ordinarySet a.methods 2 7 key (.big a.next) wrapper (a.world s) =
      some ⟨a.recorded s, .error (.error .typeError), a.setterLog⟩ := by
  unfold setterLog
  rw [forward]
  rfl'

theorem Args.redirected (a : Args) (s : Heap) (direct : a.forward = false) :
    ordinarySet a.methods 2 7 key (.big a.next) target (a.world s) =
      some ⟨put (a.recorded s) 7 (instanceObj 0 a.written), .ok true, a.setterLog⟩ := by
  unfold setterLog
  rw [direct]
  rfl'

private theorem Args.missing (a : Args) (ok : Locals.Realm s) (off : a.route = none) :
    Proxy.method a.dispatch 8 Proxy.setKey (a.world s) = some ⟨a.world s, .ok none, []⟩ := by
  apply Proxy.method_missing (v := .undef) _ (Or.inl rfl)
  have path : Resolves (a.world s) Proxy.setKey 8 2 none := by
    have desc : (a.world s) 8 = a.handler := rfl
    apply Resolves.parent (y := 0)
      (by rw [desc, handler, off]; rfl) (by rfl)
    have root : (a.world s) 0 = {} := ok
    exact .missing (by rw [root]; rfl) (by rw [root])
  exact path.get 0

theorem Args.performed (a : Args) (ok : Locals.Realm s) :
    a.write (a.world s) = some ⟨a.after s, a.status, a.writeLog⟩ := by
  cases a with
  | mk initial next start bump transform route report =>
    cases route with
    | none =>
      let args : Args := ⟨initial, next, start, bump, transform, none, report⟩
      exact Proxy.forward_set (args.missing ok rfl)
        (ys := args.setterLog) (by rfl')
    | some b =>
      cases b
      · cases report with
        | none => rfl'
        | some value => cases value <;> rfl'
      · rfl'

theorem Args.partial (a : Args) (ok : Locals.Realm s) (wrong : a.forward = true) :
    let t := a.recorded s
    a.write (a.world s) = some ⟨t, .error (.error .typeError), a.writeLog⟩ ∧
    t 7 = (a.world s) 7 ∧ t 11 = cell (some a.count) := by
  refine ⟨?_, rfl, rfl⟩
  simpa only [after, status, wrong, ite_true] using a.performed ok

theorem Args.committed (a : Args) (ok : Locals.Realm s) (direct : a.forward = false)
    (refused : a.report = some false) :
    let t := a.after s
    let set := a.write
    let v := Val.big a.next
    SetResult.assignment v set (a.world s) = some ⟨t, .error (.error .typeError), a.writeLog⟩ ∧
    SetResult.reflect set (a.world s) = some ⟨t, .ok (.bool false), a.writeLog⟩ ∧
    t 7 = instanceObj 0 a.written ∧ t 11 = cell (some a.count) := by
  have no : a.status = .ok false := by simp [status, direct, refused]
  have hit := a.performed ok
  rw [no] at hit
  obtain ⟨strict, reflect⟩ := SetResult.refused hit (.big a.next)
  exact ⟨strict, reflect, by simp [after, direct], by rw [after, direct]; rfl⟩

def assignedKey : Key := .str [97,115,115,105,103,110,101,100]
def acceptedKey : Key := .str [97,99,99,101,112,116,101,100]
def threwKey : Key := .str [116,104,114,101,119]
def attemptsKey : Key := .str [97,116,116,101,109,112,116,115]

private def data (v : Val) : Descriptor := ⟨.data v true, true, true⟩

def output (slots : SetResult.Slots) (value count : Val) : Obj :=
  {proto := some 0,
   props := [(assignedKey, data slots.assigned), (acceptedKey, data slots.accepted),
     (threwKey, data (.bool slots.threw)), (key, data value), (attemptsKey, data count)]}

def Args.slots (a : Args) (strict : Bool) :=
  SetResult.record strict (SetResult.promote strict (.big a.next) a.status)

def Args.body (a : Args) (strict : Bool) : Action Ref := do
  let slots ← SetResult.attempt strict (.big a.next) a.write
  let value ← ordinaryGet a.methods 2 7 key target
  let count ← ordinaryGet noHooks 1 11 key audit
  fun t => some ⟨put t 12 (output slots value count), .ok 12, []⟩

def Args.result (a : Args) (strict : Bool) : Obj :=
  output (a.slots strict) (.big a.final) (.big a.count)

def Args.bodyLog (a : Args) := a.writeLog ++ [.call (getter 0) target []]

theorem Args.reads (a : Args) (s : Heap) :
    ordinaryGet a.methods 2 7 key target (a.after s) =
      some ⟨a.after s, .ok (.big a.final), [.call (getter 0) target []]⟩ ∧
    ordinaryGet noHooks 1 11 key audit (a.after s) =
      some ⟨a.after s, .ok (.big a.count), []⟩ := by
  unfold after final
  split <;> exact ⟨by rfl', by rfl'⟩

theorem Args.body_executed (a : Args) (ok : Locals.Realm s) (strict : Bool) :
    a.body strict (a.world s) =
      some ⟨put (a.after s) 12 (a.result strict), .ok 12, a.bodyLog⟩ := by
  obtain ⟨value, count⟩ := a.reads s
  simp [body, Bind.bind, bindAction, SetResult.attempted (a.performed ok), value, count,
    bodyLog, result, slots]

def Args.invoke (a : Args) (strict : Bool) : Action Ref := fun s =>
  (do
    let _ ← Factory.construct 0 0 a.initial
    fun t => a.body strict (a.wrap t)) (a.before s)

def Args.outcome (a : Args) (s : Heap) (strict : Bool) : Finish Ref :=
  ⟨put (a.after s) 12 (a.result strict), .ok 12,
    [.privateAdd 7 0, .privateSet 7 0 (.big a.initial)] ++ a.bodyLog⟩

theorem Args.invoked (a : Args) (ok : Locals.Realm s) (strict : Bool) :
    a.invoke strict s = some (a.outcome s strict) := by
  unfold invoke outcome
  exact bind_ok (Factory.constructed _ _ _ _) (a.body_executed ok strict)

def Frame (s t : Heap) := ∀ r : Ref, r ∉ [2,3,7,8,9,11,12] → t r = s r

theorem Args.frame (a : Args) (s : Heap) (strict : Bool) : Frame s (a.outcome s strict).heap := by
  intro r unchanged
  simp at unchanged
  unfold outcome after
  split <;> simp [recorded, world, wrap, before, Classes.install, refs,
    proto, Factory.ctor, linkClass, unchanged]

end ECMA.Objects.Setter
