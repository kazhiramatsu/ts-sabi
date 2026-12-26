import ObjectProxyPrototype
import ObjectFactory

/- A closed receiver experiment. Locations 2–7 implement the class
   and its instance, 8–11 the handler, proxy and trap closures, 12 the
   returned ordinary object. The proxy has its own empty private list.
   The target is an extensible ordinary object. There are no mutations
   between constructing it and returning the result.
   ECMA-262 (2025), §§10.5.1, 10.5.8, 13.10, 14.15 and 28.1.5. -/
namespace ECMA.Objects.Receiver
open Classes (key realm)
open Factory (ctor proto refs getter brandFn ownsKey valueDesc method instanceObj)

inductive Get where
  | missing
  | implicitTarget
  | explicit (useProxy : Bool)
  | branch (yes no : Bool)
  deriving DecidableEq

inductive Parent where
  | missing
  | reflect
  | hidden
  deriving DecidableEq

-- none is a missing trap. A get trap can use the target (false)
-- or pass the actual receiver (true) down to Reflect.get.
def Get.choice (through : Bool) : Get → Option Bool
  | .missing => none
  | .implicitTarget => some false
  | .explicit b => some b
  | .branch yes no => some (if through then yes else no)

def Parent.same (h : Parent) := decide (h ≠ .hidden)

def target := Val.ref 7
def wrapper := Val.ref 9
def proxy := Proxy.live 7 8

def handler (g : Option Bool) (h : Parent) : Obj :=
  let get := if g.isSome then [(Proxy.getKey, ⟨.data (.ref 10) true, true, true⟩)] else []
  let parent := if h = .missing then [] else
    [(Proxy.getPrototypeKey, ⟨.data (.ref 11) true, true, true⟩)]
  {proto := some 0, props := get ++ parent}

def install (s : Heap) : Heap :=
  let linked := linkClass s realm (refs 0) .base
  let props := ((linked (proto 0)).define key (valueDesc 0)).define ownsKey (method (brandFn 0))
  put linked (proto 0) props

def prepare (v : Int) (s : Heap) : Heap := put (install s) 7 (instanceObj 0 v)

def wrap (g : Option Bool) (h : Parent) (s : Heap) := put (put s 8 (handler g h)) 9 {}

def world (s : Heap) (v : Int) (g : Option Bool) (h : Parent) := wrap g h (prepare v s)

-- Reflect.get omits the receiver only in the implicitTarget form.
-- In that case the target itself is the receiver. The fallback of
-- Proxy.get instead forwards the original receiver unchanged.
def hooks (g : Option Bool) (h : Parent) : Hooks
  | 10, _, [.ref t, k, r] => do
    let some name := Proxy.asKey k | typeError
    ordinaryGet Factory.hooks 2 t name (if g.getD true then r else .ref t)
  | 11, _, [.ref t] => fun s =>
    if h = .hidden then ret (.prim .null) s
    else ret (Proxy.protoValue (s t).proto) s
  | fn, self, args => Factory.hooks fn self args

def dispatch (g : Option Bool) (h : Parent) :=
  Proxy.ordinary (hooks g h) (fun f => f == 10 || f == 11) 2

def get (g : Option Bool) (h : Parent) := proxy.get (dispatch g h) key wrapper
def same (g : Option Bool) (h : Parent) := proxy.instanceOf (dispatch g h) (ctor 0) 2

def owns : Action Val := do
  let .ref fn ← ordinaryGet Factory.hooks 2 7 ownsKey target | typeError
  call Factory.hooks fn target [wrapper]

def raw (v : Int) (g : Option Bool) : Except Abrupt Val :=
  if g.getD true then .error (.error .typeError) else .ok (.big v)

def getLog (g : Option Bool) : List Event :=
  let receiver := if g.getD true then wrapper else target
  let call := Event.call (getter 0) receiver []
  if g.isSome then [.call 10 (.ref 8) [target, key.value, wrapper], call] else [call]

def parentLog (h : Parent) : List Event :=
  if h = .missing then [] else [.call 11 (.ref 8) [target]]

variable {s : Heap}

private theorem missingGet (ok : Locals.Realm s) (v : Int) (h : Parent) :
    let t := world s v none h
    Proxy.method (dispatch none h) 8 Proxy.getKey t = some ⟨t, .ok none, []⟩ := by
  apply Proxy.method_missing (v := .undef) _ (Or.inl rfl)
  let t := world s v none h
  have path : Resolves t Proxy.getKey 8 2 none := by
    apply Resolves.parent (y := 0) (by cases h <;> rfl') (by cases h <;> rfl')
    have root : t 0 = {} := by exact ok
    exact .missing (by rw [root]; rfl) (by rw [root])
  exact path.get 0

private theorem missingParent (ok : Locals.Realm s) (v : Int) (g : Option Bool) :
    let t := world s v g .missing
    Proxy.method (dispatch g .missing) 8 Proxy.getPrototypeKey t = some ⟨t, .ok none, []⟩ := by
  apply Proxy.method_missing (v := .undef) _ (Or.inl rfl)
  let t := world s v g .missing
  have path : Resolves t Proxy.getPrototypeKey 8 2 none := by
    apply Resolves.parent (y := 0) (by cases g <;> rfl') (by cases g <;> rfl')
    have root : t 0 = {} := by exact ok
    exact .missing (by rw [root]; rfl) (by rw [root])
  exact path.get 0

theorem get_result (ok : Locals.Realm s) (v : Int) (g : Option Bool) (h : Parent) :
    let t := world s v g h
    get g h t = some ⟨t, raw v g, getLog g⟩ := by
  cases g with
  | none =>
    exact Proxy.forward_get (missingGet ok v h)
      (ys := [.call (getter 0) wrapper []]) (by rfl')
  | some b => cases b <;> rfl'

theorem same_result (ok : Locals.Realm s) (v : Int) (g : Option Bool) (h : Parent) :
    let t := world s v g h
    same g h t = some ⟨t, .ok h.same, parentLog h⟩ := by
  cases h with
  | missing =>
    have parent := Proxy.forward_prototype (target := 7) (missingParent ok v g)
    exact (Proxy.instanceOf_observed (ctor := ctor 0) (y := proto 0)
      (s := world s v g .missing) (xs := []) (fuel := 2) (ok := true) (by rfl')
      parent (by rfl')).1
  | reflect => cases g <;> rfl'
  | hidden => cases g <;> rfl'

theorem owns_result (s : Heap) (v : Int) (g : Option Bool) (h : Parent) :
    let t := world s v g h
    owns t = some ⟨t, .ok (.bool false), [.call (brandFn 0) target [wrapper]]⟩ := by rfl'

theorem target_value (s : Heap) (v : Int) (g : Option Bool) (h : Parent) :
    let t := world s v g h
    Factory.readValue 0 t = some ⟨t, .ok (.big v), [.call (getter 0) target []]⟩ := by rfl'

def recover (a : Action Val) : Action Val := fun s => do
  let out ← a s
  match out.result with
  | .ok _ => some out
  | .error _ => some ⟨out.heap, .ok .undef, out.events⟩

def recovered (v : Int) (g : Option Bool) := if g.getD true then Val.undef else .big v

theorem caught (ok : Locals.Realm s) (v : Int) (g : Option Bool) (h : Parent) :
    let t := world s v g h
    recover (get g h) t = some ⟨t, .ok (recovered v g), getLog g⟩ := by
  simp only [recover, get_result ok, raw, recovered]
  split <;> rfl

def targetKey : Key := .str [116,97,114,103,101,116]
def output (value actual : Val) (isInstance : Bool) (branded : Val) : Obj :=
  {proto := some 0,
   props := [(key, ⟨.data value true, true, true⟩), (targetKey, ⟨.data actual true, true, true⟩),
     (Factory.sameKey, ⟨.data (.bool isInstance) true, true, true⟩),
     (ownsKey, ⟨.data branded true, true, true⟩)]}

def body (g : Option Bool) (h : Parent) : Action Ref := do
  let value ← recover (get g h)
  let actual ← Factory.readValue 0
  let isInstance ← same g h
  let branded ← owns
  fun t => some ⟨put t 12 (output value actual isInstance branded), .ok 12, []⟩

def result (v : Int) (g : Option Bool) (h : Parent) :=
  output (recovered v g) (.big v) h.same (.bool false)

def log (g : Option Bool) (h : Parent) : List Event :=
  getLog g ++ [.call (getter 0) target []] ++ parentLog h ++ [.call (brandFn 0) target [wrapper]]

theorem body_executed (ok : Locals.Realm s) (v : Int) (g : Option Bool) (h : Parent) :
    let t := world s v g h
    body g h t = some ⟨put t 12 (result v g h), .ok 12, log g h⟩ := by
  simp [body, Bind.bind, bindAction, caught ok, target_value, same_result ok, owns_result, log, result]

def invoke (v : Int) (g : Option Bool) (h : Parent) : Action Ref := fun s =>
  (do
    let _ ← Factory.construct 0 0 v
    fun t => body g h (wrap g h t)) (install s)

def outcome (s : Heap) (v : Int) (g : Option Bool) (h : Parent) : Finish Ref :=
  ⟨put (world s v g h) 12 (result v g h), .ok 12,
    [.privateAdd 7 0, .privateSet 7 0 (.big v)] ++ log g h⟩

theorem invoked (ok : Locals.Realm s) (v : Int) (g : Option Bool) (h : Parent) :
    invoke v g h s = some (outcome s v g h) := by
  unfold invoke outcome
  exact bind_ok (Factory.constructed _ _ _ _) (body_executed ok v g h)

theorem frame (s : Heap) (v : Int) (g : Option Bool) (h : Parent) (r : Ref)
    (outside : r ∉ [2,3,7,8,9,12]) : (outcome s v g h).heap r = s r := by
  simp at outside
  simp [outcome, world, wrap, prepare, install, refs, proto, ctor, linkClass, outside]

end ECMA.Objects.Receiver
