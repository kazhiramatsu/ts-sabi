import ObjectProxy
import ObjectAssignLaws

/- ECMA-262 (2025), §§10.1.9.2, 10.5.5–6, 10.5.8–9 and 20.1.2.1.
   The heap has one distinguished proxy. Its slots stay fixed for the
   duration of the call. The target, handler, array-like results and
   prototype chains consulted here are ordinary. A path through the
   distinguished proxy inside such a lookup is unsupported.

   The getOwnPropertyDescriptor and defineProperty traps must be absent
   without observable lookup effects whenever forwarding uses them. This
   is checked in the current heap, including after a trap or accessor
   ran. Other handler getters are allowed to run and throw. -/
namespace ECMA.Objects.Proxy

structure Context where
  proxyRef : Ref
  slots : Proxy
  hooks : Hooks
  callable : Ref → Bool
  fuel : Nat

namespace Context

def descriptorKey : Key := .str ("getOwnPropertyDescriptor".toList.map fun c => c.toNat.toUInt16)
def defineKey : Key := .str ("defineProperty".toList.map fun c => c.toNat.toUInt16)

-- Outer none means unsupported. An absent ordinary descriptor is some none.
def lookup (c : Context) (s : Heap) (k : Key) : Nat → Ref → Option (Option Descriptor)
  | 0, _ => none
  | n+1, x =>
    if x = c.proxyRef then none else
      match (s x).own k with
      | some d => some (some d)
      | none => match (s x).proto with
        | none => some none
        | some parent => c.lookup s k n parent

def quiet (c : Context) (s : Heap) (handler : Ref) (name : Key) : Bool :=
  match c.lookup s name c.fuel handler with
  | some none
  | some (some ⟨.data (.prim .undef) _, _, _⟩)
  | some (some ⟨.data (.prim .null) _, _, _⟩)
  | some (some ⟨.accessor none _, _, _⟩) => true
  | _ => false

def liveAction (c : Context) (f : Ref → Ref → Action α) : Action α :=
  match c.slots with
  | .revoked => typeError
  | .live t h => if t = c.proxyRef ∨ h = c.proxyRef then unsupported else f t h

def read (c : Context) (x : Ref) (k : Key) (receiver : Val) : Action Val := fun s => do
  let desc ← c.lookup s k c.fuel x
  readDescriptor c.hooks receiver desc s

def own (c : Context) (x : Ref) (k : Key) : Action (Option Descriptor) :=
  if x = c.proxyRef then
    c.liveAction fun t h s =>
      if c.quiet s h descriptorKey then ret ((s t).own k) s else none
  else fun s => ret ((s x).own k) s

-- Only the data path uses the receiver's own descriptor and defines on
-- it. A proxy with silent forwarding traps redirects both queries to t.
def writeReceiver (c : Context) (receiver : Val) (k : Key) (v : Val) : Action Bool :=
  match receiver with
  | .ref x =>
    if x = c.proxyRef then
      c.liveAction fun t h s =>
        if c.quiet s h descriptorKey && c.quiet s h defineKey then writeData (.ref t) k v s
        else none
    else writeData receiver k v
  | .prim _ => ret false

def write (c : Context) (x : Ref) (k : Key) (v receiver : Val) : Action Bool := fun s => do
  let desc ← c.lookup s k c.fuel x
  match desc with
  | none | some ⟨.data _ true, _, _⟩ => c.writeReceiver receiver k v s
  | _ => setDescriptor c.hooks k v receiver desc s

def dispatch (c : Context) : Dispatch := ⟨c.hooks, c.callable, c.read, c.write⟩

def methods (c : Context) : Methods where
  keys x := if x = c.proxyRef then
      c.liveAction fun t h => (live t h).ownKeys c.dispatch
    else fun s => ret (s x).ownKeys s
  own := c.own
  get x k receiver := if x = c.proxyRef then
      c.liveAction fun t h => (live t h).get c.dispatch k receiver
    else c.read x k receiver
  set x k v receiver := if x = c.proxyRef then
      c.liveAction fun t h => (live t h).set c.dispatch k v receiver
    else c.write x k v receiver

variable {c : Context} {t h x y : Ref} {k name : Key} {s s₁ s₂ : Heap} {n : Nat}
    {desc : Option Descriptor} {receiver v : Val} {xs ys : List Event}

theorem lookup_resolves (found : c.lookup s k n x = some desc) :
    ∃ m ≤ n, Resolves s k x m desc := by
  induction n generalizing x with
  | zero => cases found
  | succ n ih =>
    rw [lookup] at found
    split at found
    · contradiction
    split at found
    · cases found
      exact ⟨1, by omega, .own (by assumption)⟩
    split at found
    · cases found
      exact ⟨1, by omega, .missing (by assumption) (by assumption)⟩
    · obtain ⟨m, bound, rest⟩ := ih found
      exact ⟨m+1, by omega, .parent (by assumption) (by assumption) rest⟩

theorem read_ordinary (found : c.lookup s k c.fuel x = some desc) :
    c.read x k receiver s = ordinaryGet c.hooks c.fuel x k receiver s := by
  obtain ⟨m, le, path⟩ := lookup_resolves found
  have runs := path.get (hooks := c.hooks) (self := receiver) (c.fuel - m)
  rw [Nat.add_sub_of_le le] at runs
  simp [read, found, runs]

theorem quiet_method (silent : c.quiet s h name) :
    method c.dispatch h name s = some ⟨s, .ok none, []⟩ := by
  unfold quiet at silent
  split at silent <;> try contradiction
  all_goals simp_all [method, dispatch, read, readDescriptor, Bind.bind, bindAction, ret, Val.undef]

structure Wraps (c : Context) (target handler : Ref) : Prop where
  active : c.slots = live target handler
  target_ne : target ≠ c.proxyRef
  handler_ne : handler ≠ c.proxyRef

theorem Wraps.action (w : c.Wraps t h) (f : Ref → Ref → Action α) :
    c.liveAction f = f t h := by
  simp [liveAction, w.active, w.target_ne, w.handler_ne]

theorem Wraps.own (w : c.Wraps t h) (silent : c.quiet s h descriptorKey) :
    c.methods.own c.proxyRef k s = some ⟨s, .ok ((s t).own k), []⟩ := by
  simp [methods, Context.own, liveAction, w.active, w.target_ne, w.handler_ne, silent, ret]

theorem Wraps.keys (w : c.Wraps t h) :
    c.methods.keys c.proxyRef = (live t h).ownKeys c.dispatch := by
  simp [methods, w.action]

theorem Wraps.get (w : c.Wraps t h) :
    c.methods.get c.proxyRef k receiver = (live t h).get c.dispatch k receiver := by
  simp [methods, w.action]

theorem Wraps.set (w : c.Wraps t h) :
    c.methods.set c.proxyRef k v receiver = (live t h).set c.dispatch k v receiver := by
  simp [methods, w.action]

theorem revoked_methods (off : c.slots = revoked) (k : Key) (v receiver : Val) :
    c.methods.keys c.proxyRef = typeError ∧ c.methods.own c.proxyRef k = typeError ∧
    c.methods.get c.proxyRef k receiver = typeError ∧
    c.methods.set c.proxyRef k v receiver = typeError := by
  simp [methods, own, liveAction, off]

theorem Wraps.forward_get (w : c.Wraps t h) (absent : c.quiet s h getKey) :
    c.methods.get c.proxyRef k receiver s = c.read t k receiver s := by
  rw [w.get]
  simp only [Proxy.get, Proxy.dispatch, Bind.bind, bindAction, quiet_method absent,
    Option.bind_some, List.nil_append]
  dsimp only [dispatch]
  cases c.read t k receiver s <;> rfl

theorem Wraps.forward_set (w : c.Wraps t h) (absent : c.quiet s h setKey) :
    c.methods.set c.proxyRef k v receiver s = c.write t k v receiver s := by
  rw [w.set]
  simp only [Proxy.set, Proxy.dispatch, Bind.bind, bindAction, quiet_method absent,
    Option.bind_some, List.nil_append]
  dsimp only [dispatch]
  cases c.write t k v receiver s <;> rfl

theorem Wraps.getter (w : c.Wraps t h) (absent : c.quiet s h getKey)
    {getter : Ref} {setter : Option Ref} {e b : Bool}
    (found : c.lookup s k c.fuel t = some (some ⟨.accessor (some getter) setter, e, b⟩)) :
    c.methods.get c.proxyRef k receiver s = call c.hooks getter receiver [] s := by
  rw [w.forward_get absent]
  simp [read, found, readDescriptor]

theorem Wraps.setter (w : c.Wraps t h) (absent : c.quiet s h setKey)
    {getter : Option Ref} {setter : Ref} {e b : Bool}
    (found : c.lookup s k c.fuel t = some (some ⟨.accessor getter (some setter), e, b⟩)) :
    c.methods.set c.proxyRef k v receiver s =
      (call c.hooks setter receiver [v] >>= fun _ => ret true) s := by
  rw [w.forward_set absent]
  simp [write, found, setDescriptor]

theorem Wraps.write_target (w : c.Wraps t h)
    (inspect : c.quiet s h descriptorKey) (define : c.quiet s h defineKey) :
    c.writeReceiver (.ref c.proxyRef) k v s = writeData (.ref t) k v s := by
  simp [writeReceiver, liveAction, w.active, w.target_ne, w.handler_ne, inspect, define]

theorem Wraps.data (w : c.Wraps t h) (absent : c.quiet s h setKey)
    (inspect : c.quiet s h descriptorKey) (define : c.quiet s h defineKey)
    (found : c.lookup s k c.fuel t = some desc)
    (permitted : desc = none ∨ ∃ old e b, desc = some ⟨.data old true, e, b⟩) :
    c.methods.set c.proxyRef k v (.ref c.proxyRef) s = writeData (.ref t) k v s := by
  rw [w.forward_set absent]
  rcases permitted with rfl | ⟨old, e, b, rfl⟩ <;>
    simp only [write, found, Option.bind_eq_bind, Option.bind_some] <;>
    exact w.write_target inspect define

theorem Wraps.create (w : c.Wraps t h) (absent : c.quiet s h setKey)
    (inspect : c.quiet s h descriptorKey) (define : c.quiet s h defineKey)
    (missing : c.lookup s k c.fuel t = some none) (openTarget : (s t).extensible) :
    c.methods.set c.proxyRef k v (.ref c.proxyRef) s =
      some ⟨put s t ((s t).define k { kind := .data v true }), .ok true, [.define t k v]⟩ := by
  obtain ⟨_, _, path⟩ := lookup_resolves missing
  have gone : (s t).own k = none := by cases path <;> assumption
  rw [w.data absent inspect define missing (.inl rfl)]
  simp [writeData, dataDescriptor, gone, openTarget]
  rfl

theorem Wraps.falsy (w : c.Wraps t h) {fn : Ref} {result : Val}
    (lookup : method c.dispatch h setKey s = some ⟨s₁, .ok (some fn), xs⟩)
    (body : c.hooks fn (.ref h) [.ref t, k.value, v, receiver] s₁ = some ⟨s₂, .ok result, ys⟩)
    (negative : result.truth = false) :
    requireSet (c.methods.set c.proxyRef k v receiver) s =
      some ⟨s₂, .error (.error .typeError),
        xs ++ .call fn (.ref h) [.ref t, k.value, v, receiver] :: ys⟩ := by
  rw [w.set]
  have hit := Proxy.trapped_set (target := t) (k := k) (v := v) (receiver := receiver) lookup body
  rw [set_falsy _ _ _ negative] at hit
  simp [requireSet, Bind.bind, bindAction, hit, typeError, abrupt]

-- A source descriptor and getter are observed before any target trap.
-- For the supported descriptor-forwarding case, own never mutates.
theorem copy_checked {src dst : Ref} {kind : Property} {config : Bool}
    {r : Except Abrupt Unit}
    (found : c.methods.own src k s = some ⟨s, .ok (some ⟨kind, true, config⟩), []⟩)
    (got : c.methods.get src k (.ref src) s = some ⟨s₁, .ok v, xs⟩)
    (sent : requireSet (c.methods.set dst k v (.ref dst)) s₁ = some ⟨s₂, r, ys⟩) :
    copyKey c.methods dst src k s = some ⟨s₂, r, .inspect src k :: (xs ++ ys)⟩ := by
  apply bind_ok (v := ()) (xs := [.inspect src k]) (ys := xs ++ ys) (t := s) rfl
  apply bind_ok (xs := []) (ys := xs ++ ys) found
  exact bind_ok got sent

theorem Wraps.assign_falsy (w : c.Wraps t h)
    {src fn : Ref} {s₃ s₄ : Heap} {zs events : List Event} {ks : List Key} {result : Val}
    {kind : Property} {config : Bool}
    (snapshot : c.methods.keys src s = some ⟨s₁, .ok (k :: ks), xs⟩)
    (found : c.methods.own src k s₁ = some ⟨s₁, .ok (some ⟨kind, true, config⟩), []⟩)
    (got : c.methods.get src k (.ref src) s₁ = some ⟨s₂, .ok v, ys⟩)
    (lookup : method c.dispatch h setKey s₂ = some ⟨s₃, .ok (some fn), zs⟩)
    (body : c.hooks fn (.ref h) [.ref t, k.value, v, .ref c.proxyRef] s₃ =
      some ⟨s₄, .ok result, events⟩)
    (negative : result.truth = false) (sources : List Val) :
    objectAssign c.methods c.proxyRef (.ref src :: sources) s =
      some ⟨s₄, .error (.error .typeError),
        xs ++ .keys src (k :: ks) :: .inspect src k ::
          (ys ++ (zs ++ .call fn (.ref h) [.ref t, k.value, v, .ref c.proxyRef] :: events))⟩ := by
  have failed := copy_checked found got (w.falsy (k := k) (v := v)
    (receiver := .ref c.proxyRef) lookup body negative)
  apply no_rollback
  rw [assignOne]
  apply bind_ok snapshot
  exact bind_ok (v := ()) (xs := [.keys src (k :: ks)]) (t := s₁) rfl
    (Copies.stop (rest := ks) failed).sound

end Context
end ECMA.Objects.Proxy
