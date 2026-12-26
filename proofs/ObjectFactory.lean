import ObjectMembership
import ObjectLocalSpec

/- Each class definition allocates a distinct constructor, prototype,
   method closures and private name. A class defined at module scope is
   evaluated once. A class expression or declaration in the factory body
   is evaluated per call. We reserve six locations per invocation in a
   fresh region disjoint from the two unmodified realm prototypes.
   ECMA-262 (2025), §§7.3.21, 7.3.27–33, 13.10 and 15.7. -/
namespace ECMA.Objects.Factory
open Source
open Classes (key realm)
open Locals (noHooks)

inductive Definition where
  | expression (binding : Ident)
  | declaration
  | shared
  deriving DecidableEq

structure Program where
  name : Ident
  input : Ident
  form : Definition
  className : Ident
  field : Ident
  arg : Ident
  init : Locals.Expr
  actual : Locals.Expr
  deriving DecidableEq

def Program.shared (p : Program) := decide (p.form = .shared)
def Program.owner (p : Program) (i : Nat) := if p.shared then 0 else i
def Program.value (p : Program) (x : Int) := p.init.eval (p.actual.eval x 0) 0

def ctor (k : Nat) := 6*k + 2
def proto (k : Nat) := 6*k + 3
def getter (k : Nat) := 6*k + 4
def testFn (k : Nat) := 6*k + 5
def brandFn (k : Nat) := 6*k + 6
def obj (i : Nat) := 6*i + 7
def refs (k : Nat) : ClassRefs := ⟨ctor k, proto k⟩

def Program.scope (p : Program) (k : Nat) : PrivateScope :=
  ⟨k, [p.field.map UInt16.ofNat]⟩

theorem Program.lexical (p : Program) (k : Nat) (outer : List PrivateScope) :
    resolvePrivate (p.scope k :: outer) (p.field.map UInt16.ofNat) = some k := by
  rw [resolvePrivate_here _ (by simp [scope])]
  simp [scope, PrivateScope.name]

theorem Program.fresh (p : Program) {i j : Nat} (before : i < j) :
    (p.scope i).name (p.field.map UInt16.ofNat) ≠
    (p.scope j).name (p.field.map UInt16.ofNat) :=
  PrivateScope.fresh (by simpa [scope, PrivateScope.limit] using Nat.succ_le_of_lt before)
    (by simp [scope]) _

def sameKey : Key := .str [115,97,109,101]
def ownsKey : Key := .str [111,119,110,115]

def valueDesc (k : Nat) : Descriptor := ⟨.accessor (some (getter k)) none, false, true⟩
def method (fn : Ref) : Descriptor := ⟨.data (.ref fn) true, false, true⟩

def publish (k : Nat) (o : Obj) : Obj :=
  (((o.define key (valueDesc k)).define sameKey (method (testFn k))).define
    ownsKey (method (brandFn k)))

def install (s : Heap) (k : Nat) : Heap :=
  let t := linkClass s realm (refs k) .base
  put t (proto k) (publish k (t (proto k)))

def Program.start (p : Program) (s : Heap) := if p.shared then install s 0 else s

def Program.enter (p : Program) (i : Nat) (s : Heap) :=
  if p.shared then s else install s i

-- The field declaration contributes undefined during
-- InitializeInstanceElements, before the constructor body assignment.
def construct (i k : Nat) (v : Int) : Action Ref := fun s => do
  let t := newInstance s (obj i) (refs k)
  (do
    privateAdd (obj i) k (.field .undef)
    privateSet noHooks (.ref (obj i)) k (.big v)
    ret (obj i)) t

def Program.invoke (p : Program) (i : Nat) (x : Int) : Action Ref := fun s =>
  construct i (p.owner i) (p.value x) (p.enter i s)

def instanceObj (k : Nat) (v : Int) : Obj :=
  {proto := some (proto k), privates := [(k, .field (.big v))]}

def Program.step (p : Program) (s : Heap) (i : Nat) (x : Int) :=
  put (p.enter i s) (obj i) (instanceObj (p.owner i) (p.value x))

def Program.events (p : Program) (i : Nat) (x : Int) : List Event :=
  [.privateAdd (obj i) (p.owner i), .privateSet (obj i) (p.owner i) (.big (p.value x))]

private theorem overwrite (s : Heap) (y : Ref) (a b : Obj) :
    put (put s y a) y b = put s y b := by
  funext x
  by_cases eq : x = y <;> simp [put, eq]

theorem constructed (s : Heap) (i k : Nat) (v : Int) :
    construct i k v s = some ⟨put s (obj i) (instanceObj k v), .ok (obj i),
      [.privateAdd (obj i) k, .privateSet (obj i) k (.big v)]⟩ := by
  let t : Heap := put s (obj i) {proto := some (proto k), privates := [(k, .field .undef)]}
  have add : privateAdd (obj i) k (.field .undef) (newInstance s (obj i) (refs k)) =
      some ⟨t, .ok (), [.privateAdd (obj i) k]⟩ := by
    simp [privateAdd, privateFind, newInstance, refs, t, commit, overwrite]
  have write : privateSet noHooks (.ref (obj i)) k (.big v) t =
      some ⟨put s (obj i) (instanceObj k v), .ok (), [.privateSet (obj i) k (.big v)]⟩ := by
    simp [privateSet, privateFind, t, commit, overwrite]
    change put s (obj i) {proto := some (proto k), privates :=
      if k = k then [(k, .field (.big v))] else [(k, .field .undef)]} = _
    simp [instanceObj]
  exact bind_ok add (bind_ok (ys := []) write rfl)

theorem Program.executed (p : Program) (s : Heap) (i : Nat) (x : Int) :
    p.invoke i x s = some ⟨p.step s i x, .ok (obj i), p.events i x⟩ :=
  constructed _ _ _ _

structure Ready (s : Heap) (k : Nat) : Prop where
  link : (s (ctor k)).own prototypeKey = some ⟨.data (.ref (proto k)) false, false, false⟩
  parent : (s (proto k)).proto = some 0
  value : (s (proto k)).own key = some (valueDesc k)
  same : (s (proto k)).own sameKey = some (method (testFn k))
  owns : (s (proto k)).own ownsKey = some (method (brandFn k))

theorem installed (s : Heap) (k : Nat) : Ready (install s k) k := by
  have ne : ctor k ≠ proto k := by unfold ctor proto; omega
  constructor <;>
    simp only [install, linkClass, refs, put_here, put_other _ _ ne, put_other _ _ (Ne.symm ne)]
    <;> rfl'

theorem install_frame (s : Heap) (k : Nat) {r : Ref} (lower : r < ctor k) :
    install s k r = s r := by
  have left : r ≠ ctor k := Nat.ne_of_lt lower
  have right : r ≠ proto k := Nat.ne_of_lt (Nat.lt_trans lower (by unfold proto ctor; omega))
  simp [install, linkClass, refs, left, right]

theorem Program.frame (p : Program) (s : Heap) (i : Nat) (x : Int)
    {r : Ref} (lower : r < ctor i) :
    p.step s i x r = s r := by
  have ne : r ≠ obj i := Nat.ne_of_lt (Nat.lt_trans lower (by unfold obj ctor; omega))
  simp only [step, put_other _ _ ne, enter]
  split
  · rfl
  · exact install_frame _ _ lower

theorem Ready.preserve {s t : Heap} {k : Nat} (ready : Ready s k)
    (a : t (ctor k) = s (ctor k)) (b : t (proto k) = s (proto k)) : Ready t k := by
  constructor
  · rw [a]; exact ready.link
  · rw [b]; exact ready.parent
  · rw [b]; exact ready.value
  · rw [b]; exact ready.same
  · rw [b]; exact ready.owns

structure Live (p : Program) (s : Heap) (i : Nat) (x : Int) : Prop where
  realm : Locals.Realm s
  ready : Ready s (p.owner i)
  cell : s (obj i) = instanceObj (p.owner i) (p.value x)

theorem Program.owner_le (p : Program) (i : Nat) : p.owner i ≤ i := by
  unfold owner
  split <;> simp

theorem Program.same_owner (p : Program) {i j : Nat} (ne : i ≠ j) :
    decide (p.owner i = p.owner j) = p.shared := by
  unfold owner
  cases p.shared <;> simp [ne]

variable {s : Heap} {p : Program} {i j : Nat} {x y : Int}

theorem Live.preserve (live : Live p s j y) (older : j < i) (x : Int) :
    Live p (p.step s i x) j y := by
  have owner := p.owner_le j
  have bound : obj j < ctor i := by unfold obj ctor; omega
  refine ⟨?_, live.ready.preserve ?_ ?_, ?_⟩
  · exact (p.frame s i x (r := 0) (Nat.zero_lt_succ _)).trans live.realm
  · apply Program.frame
    change 6 * p.owner j + 2 < 6 * i + 2
    omega
  · apply Program.frame
    change 6 * p.owner j + 3 < 6 * i + 2
    omega
  · exact (p.frame s i x bound).trans live.cell

def Valid (p : Program) (s : Heap) := Locals.Realm s ∧ (p.shared = true → Ready s 0)

theorem Program.valid_start (p : Program) (h : Locals.Realm s) : Valid p (p.start s) := by
  unfold start
  split
  · exact ⟨(install_frame _ _ (r := 0) (by decide)).trans h, fun _ => installed s 0⟩
  · exact ⟨h, by intro; contradiction⟩

theorem Valid.step (ok : Valid p s) (i : Nat) (x : Int) :
    Valid p (p.step s i x) ∧ Live p (p.step s i x) i x := by
  have realmOk : Locals.Realm (p.step s i x) :=
    (p.frame s i x (r := 0) (Nat.zero_lt_succ _)).trans ok.1
  have now : Ready (p.enter i s) (p.owner i) := by
    unfold Program.enter Program.owner
    split
    · exact ok.2 (by assumption)
    · exact installed s i
  have loaded : Ready (p.step s i x) (p.owner i) := by
    have le := p.owner_le i
    apply now.preserve
    · exact put_other _ _ (show ctor (p.owner i) ≠ obj i by unfold ctor obj; omega)
    · exact put_other _ _ (show proto (p.owner i) ≠ obj i by unfold proto obj; omega)
  refine ⟨⟨realmOk, fun yes => ?_⟩, ⟨realmOk, loaded, put_here ..⟩⟩
  simpa only [Program.owner, yes, ↓reduceIte] using loaded

-- The two methods use different operators. Their agreement below
-- follows from class construction and the absence of later tampering.
inductive Test where
  | same | owns
  deriving DecidableEq

def Test.key : Test → Key
  | .same => sameKey
  | .owns => ownsKey

def Test.fn (k : Nat) : Test → Ref
  | .same => testFn k
  | .owns => brandFn k

def Test.evaluate (k : Nat) (other : Val) : Test → Action Bool
  | .same => defaultInstanceOf noHooks 1 2 (ctor k) other
  | .owns => privateIn k other

-- Decode the closure's defining environment from its function identity.
-- In particular, #value in other closes over the class where the method
-- was defined even if other came from a different invocation.
def hooks (fn : Ref) (receiver : Val) (args : List Val) : Action Val := do
  let k := (fn - 2) / 6
  match args with
  | [] =>
    if fn = getter k then privateGet noHooks receiver k else unsupported
  | [other] =>
    let test ← (if fn = testFn k then ret Test.same
               else if fn = brandFn k then ret Test.owns else unsupported)
    ret (.bool (← test.evaluate k other))
  | _ => unsupported

def readValue (i : Nat) : Action Val := ordinaryGet hooks 2 (obj i) key (.ref (obj i))

def Test.probe (i j : Nat) (test : Test) : Action Val := do
  let .ref fn ← ordinaryGet hooks 2 (obj i) test.key (.ref (obj i)) | typeError
  call hooks fn (.ref (obj i)) [.ref (obj j)]

theorem Live.private_find (live : Live p s i x) (k : Nat) :
    privateFind s (obj i) k =
      if k = p.owner i then some (.field (.big (p.value x))) else none := by
  simp [privateFind, live.cell, instanceObj, List.lookup_cons]
  cases eq : k == p.owner i
  · rw [ite_eq_right (beq_eq_false_iff_ne.mp eq)]
  · rw [ite_eq_left (eq_of_beq eq)]

theorem Live.value (live : Live p s i x) :
    readValue i s = some ⟨s, .ok (.big (p.value x)),
      [.call (getter (p.owner i)) (.ref (obj i)) []]⟩ := by
  have desc : Resolves s key (obj i) 2 (some (valueDesc (p.owner i))) :=
    .parent (by rw [live.cell]; rfl) (by rw [live.cell]; rfl) (.own live.ready.value)
  apply desc.getter (setter := none) (hooks := hooks) rfl _ 0
  have field : (getter (p.owner i) - 2) / 6 = p.owner i := by unfold getter; omega
  simp [hooks, field, privateGet, live.private_find, ret]

theorem Live.chain (live : Live p s j y) (k : Nat) :
    inherits s (proto k) 2 (s (obj j)).proto = some (decide (k = p.owner j)) := by
  have root := live.realm
  unfold Locals.Realm at root
  have nonzero : proto k ≠ 0 := Nat.succ_ne_zero _
  have eq : proto k = proto (p.owner j) ↔ k = p.owner j := by unfold proto; omega
  simp [inherits, safeParent, live.cell, instanceObj, live.ready.parent, nonzero, root, eq]
  split <;> simp_all only [decide_true, decide_false, Bool.not_true, Bool.not_false]

theorem Ready.evaluate {k : Nat} (ready : Ready s k) (arg : Live p s j y) (test : Test) :
    test.evaluate k (.ref (obj j)) s = some ⟨s, .ok (decide (k = p.owner j)), []⟩ := by
  cases test with
  | same => exact (defaultInstanceOf_own noHooks ready.link (arg.chain k)).1
  | owns =>
    simp only [Test.evaluate, privateIn, arg.private_find, ret]
    split <;> simp_all

theorem Live.probe (live : Live p s i x) (arg : Live p s j y) (test : Test) :
    test.probe i j s = some ⟨s, .ok (.bool (decide (p.owner i = p.owner j))),
      [.call (test.fn (p.owner i)) (.ref (obj i)) [.ref (obj j)]]⟩ := by
  have desc : Resolves s test.key (obj i) 2 (some (method (test.fn (p.owner i)))) := by
    apply Resolves.parent (by rw [live.cell]; rfl) (y := proto (p.owner i))
      (by rw [live.cell]; rfl)
    apply Resolves.own
    cases test
    · exact live.ready.same
    · exact live.ready.owns
  have read : ordinaryGet hooks 2 (obj i) test.key (.ref (obj i)) s =
      some ⟨s, .ok (.ref (test.fn (p.owner i))), []⟩ := desc.get 0
  unfold Test.probe
  apply bind_ok (ys := [.call (test.fn (p.owner i)) (.ref (obj i)) [.ref (obj j)]]) read
  apply call_result
  have field : (test.fn (p.owner i) - 2) / 6 = p.owner i := by
    cases test <;> simp only [Test.fn, testFn, brandFn, Ref] <;> omega
  have choose :
      (if test.fn (p.owner i) = testFn (p.owner i) then ret Test.same
       else if test.fn (p.owner i) = brandFn (p.owner i) then ret Test.owns
       else unsupported) s = some ⟨s, .ok test, []⟩ := by
    have ne : brandFn (p.owner i) ≠ testFn (p.owner i) := by unfold brandFn testFn; omega
    cases test <;> simp [Test.fn, ne, ret]
  simp only [hooks, field]
  apply bind_ok (ys := []) choose
  exact bind_ok (ys := []) (live.ready.evaluate arg test) rfl

-- A forged receiver with the right prototype and no private slot
-- passes instanceof only. Removing the prototype from an authentic
-- instance has the opposite effect. The two operations do not implement
-- one another on arbitrary values outside the factory protocol.
theorem Ready.forged {k : Nat} (ready : Ready s k) (j : Nat) :
    let t := newInstance s (obj j) (refs k)
    Test.same.evaluate k (.ref (obj j)) t = some ⟨t, .ok true, []⟩ ∧
    Test.owns.evaluate k (.ref (obj j)) t = some ⟨t, .ok false, []⟩ := by
  let t := newInstance s (obj j) (refs k)
  have ne : ctor k ≠ obj j := by unfold ctor obj; omega
  have link : t (ctor k) = s (ctor k) := put_other _ _ ne
  constructor
  · exact (defaultInstanceOf_own noHooks (link ▸ ready.link :
      (t (ctor k)).own prototypeKey = some ⟨.data (.ref (proto k)) false, false, false⟩)
      (x := obj j) (fuel := 2) (ok := true)
      (by simp [t, newInstance, refs, inherits, safeParent])).1
  · simp [Test.evaluate, privateIn, privateFind, newInstance, ret]

def detach (s : Heap) (i : Nat) := put s (obj i) {s (obj i) with proto := none}

theorem Live.detached (live : Live p s i x) :
    let t := detach s i
    ordinarySetPrototypeOf 0 (obj i) none s = some ⟨t, .ok true, [.prototype (obj i) none]⟩ ∧
    Test.same.evaluate (p.owner i) (.ref (obj i)) t = some ⟨t, .ok false, []⟩ ∧
    Test.owns.evaluate (p.owner i) (.ref (obj i)) t = some ⟨t, .ok true, []⟩ := by
  have ne : ctor (p.owner i) ≠ obj i := by unfold ctor obj; omega
  have link : (detach s i (ctor (p.owner i))).own prototypeKey =
      some ⟨.data (.ref (proto (p.owner i))) false, false, false⟩ := by
    rw [detach, put_other _ _ ne]
    exact live.ready.link
  refine ⟨?_, (defaultInstanceOf_own noHooks link (x := obj i) (fuel := 2) (ok := false)
    (by simp [detach, inherits, safeParent])).1, ?_⟩
  · unfold ordinarySetPrototypeOf
    apply bind_ok (ys := [.prototype (obj i) none]) (show current s = some ⟨s, .ok s, []⟩ from rfl)
    simp [live.cell, instanceObj, safeParent, detach]
    rfl
  · simp [Test.evaluate, privateIn, privateFind, detach, live.cell, instanceObj, ret]

end ECMA.Objects.Factory
