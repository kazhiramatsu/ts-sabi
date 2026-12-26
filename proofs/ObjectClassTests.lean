import ObjectClass

namespace ECMA.Objects.ClassTests

private def noHooks : Hooks := fun _ _ _ => unsupported
private def empty : Heap := fun _ => {}
private def realm : ClassRealm := ⟨1, 2⟩
private def parent : ClassRefs := ⟨3, 4⟩
private def child : ClassRefs := ⟨5, 6⟩
private def other : ClassRefs := ⟨7, 8⟩
private def key : Key := .str [120] -- x

private def outer : PrivateScope := ⟨0, [[120], [121]]⟩
private def inner : PrivateScope := ⟨outer.limit, [[120]]⟩

example : resolvePrivate [inner, outer] [120] = some 2 := by rfl
example : resolvePrivate [inner, outer] [121] = some 1 := by rfl
example : resolvePrivate [outer] [120] = some 0 := by rfl
example : resolvePrivate [inner] [121] = none := by rfl
example : outer.name [120] ≠ inner.name [120] :=
  PrivateScope.fresh (by decide +kernel) (by decide +kernel) _

private def linked : Heap :=
  linkClass (linkClass (linkClass empty realm parent .base) realm other .base)
    realm child (.subclass parent)

private def constructors : Constructors
  | 3 => some ⟨false, prepared [(0, .field (.big 1))]⟩
  | 5 => some ⟨true, prepared [(2, .field (.big 2))]⟩
  | 7 => some ⟨false, prepared [(3, .field (.big 3))]⟩
  | _ => none

private def make : Action Ref := defaultConstruct noHooks constructors 9 child 2 child.ctor

example : (linked child.ctor).proto = some parent.ctor ∧
    (linked child.prototype).proto = some parent.prototype := ⟨rfl, rfl⟩
example : (linked parent.ctor).proto = some realm.functionPrototype ∧
    (linked parent.prototype).proto = some realm.objectPrototype := ⟨rfl, rfl⟩
example : ordinaryGet noHooks 1 child.ctor prototypeKey (.ref child.ctor) linked =
    ret (.ref child.prototype) linked := by rfl
example : ordinaryGet noHooks 1 child.prototype constructorKey (.ref child.prototype) linked =
    ret (.ref child.ctor) linked := by rfl

private def created : Heap := put linked 9 {
  proto := some child.prototype
  privates := [(0, .field (.big 1)), (2, .field (.big 2))] }

example : (make linked).map (fun o => (o.result, o.events, o.heap 9)) =
    some (.ok 9, [.privateAdd 9 0, .privateAdd 9 2], created 9) := by rfl'
example : defaultConstruct noHooks constructors 9 child 1 child.ctor linked = none := by rfl
example : privateGet noHooks (.ref 9) 0 created = ret (.big 1) created := by rfl
example : privateGet noHooks (.ref 9) 2 created = ret (.big 2) created := by rfl
example : privateGet noHooks (.ref child.prototype) 2 created = typeError created := by rfl
example : privateIn 0 (.ref 9) created = ret true created := by rfl
example : privateIn 0 (.big 42) created = typeError created := by rfl
example : privateGet noHooks (.prim .null) 0 created = typeError created := by rfl
example : privateSet noHooks (.ref 9) 1 (.big 3) created = typeError created := by rfl
example : privateAdd 9 0 (.field (.big 3)) created = typeError created := by rfl
example : (created 9).ownKeys = [] := by decide +kernel

-- A prototype pointing straight at a branded object grants no access.
private def wrapper : Heap := put created 10 { proto := some 9 }
example : privateIn 0 (.ref 10) wrapper = ret false wrapper := by rfl
example : privateGet noHooks (.ref 10) 0 wrapper = typeError wrapper := by rfl
example : privateSet noHooks (.ref 10) 0 (.big 7) wrapper = typeError wrapper := by rfl

-- Static private fields belong to the defining constructor.
private def staticHeap : Heap := attachSlots linked parent.ctor [(1, .field (.big 11))]
example : privateGet noHooks (.ref parent.ctor) 1 staticHeap = ret (.big 11) staticHeap := by rfl
example : privateGet noHooks (.ref child.ctor) 1 staticHeap = typeError staticHeap := by rfl
example : (defineClass noHooks realm child (.subclass parent)
    (prepared [(4, .field (.big 5))]) (prepared [(2, .field (.big 2))]) staticHeap).map
    (fun o => (privateFind o.heap child.ctor 4, privateFind o.heap child.ctor 2,
      privateFind o.heap parent.ctor 1)) =
    some (some (.field (.big 5)), none, some (.field (.big 11))) := by rfl'

-- Public integrity constraints have no bearing on private writes.
private def sealed : Heap := put created 9 { created 9 with extensible := false }
example : (privateSet noHooks (.ref 9) 2 (.big 41) sealed).map
    (fun o => (o.events, privateFind o.heap 9 0, privateFind o.heap 9 2)) =
    some ([.privateSet 9 2 (.big 41)], some (.field (.big 1)), some (.field (.big 41))) := by rfl'

private def accessors : Heap := attachSlots created 9
  [(4, .method 20), (5, .accessor (some 21) none), (6, .accessor none (some 22))]
private def handlers : Hooks
  | 21, .ref x, [] => privateGet noHooks (.ref x) 0
  | 22, .ref x, [value] => do
    privateSet noHooks (.ref x) 0 value
    ret .undef
  | 23, .ref x, [] => ret (.ref x)
  | 24, .ref x, [] => do
    privateSet noHooks (.ref x) 0 (.big 8)
    abrupt (.thrown (.big 99))
  | _, _, _ => unsupported

example : privateGet handlers (.ref 9) 4 accessors = ret (.ref 20) accessors := by rfl
example : privateSet handlers (.ref 9) 4 .undef accessors = typeError accessors := by rfl
example : privateSet handlers (.ref 9) 5 .undef accessors = typeError accessors := by rfl
example : privateGet handlers (.ref 9) 6 accessors = typeError accessors := by rfl
example : privateGet handlers (.ref 9) 5 accessors =
    some ⟨accessors, .ok (.big 1), [.call 21 (.ref 9) []]⟩ := by rfl'
example : (privateSet handlers (.ref 9) 6 (.big 7) accessors).map
    (fun o => (o.result, o.events, privateFind o.heap 9 0)) = some (.ok (),
      [.call 22 (.ref 9) [.big 7], .privateSet 9 0 (.big 7)], some (.field (.big 7))) := by rfl'

-- A throwing initializer sees the earlier fields, keeps its effects
-- and prevents the current and following fields from being installed.
private def failing : PrivatePlan := [
  (4, .ready (.method 20)), (0, .ready (.field (.big 1))),
  (1, .compute 24), (2, .ready (.field (.big 2)))]
example : (initializePrivate handlers 9 failing empty).map
    (fun o => (o.result, o.events, (o.heap 9).privates)) =
    some (.error (.thrown (.big 99)), [.privateAdd 9 4, .privateAdd 9 0,
      .call 24 (.ref 9) [], .privateSet 9 0 (.big 8)], [(4, .method 20), (0, .field (.big 8))]) := by rfl'

-- Super starts at the method's home prototype. An own property on the
-- receiver is bypassed, while the getter still receives this object.
private def withGetter : Heap := put (put created 9
    ((created 9).define key { kind := .data (.big 0) true })) parent.prototype
    ((created parent.prototype).define key { kind := .accessor (some 23) (some 22) })

example : ordinaryGet handlers 3 9 key (.ref 9) withGetter = ret (.big 0) withGetter := by rfl'
example : superGet handlers 1 child.prototype key (.ref 9) withGetter =
    some ⟨withGetter, .ok (.ref 9), [.call 23 (.ref 9) []]⟩ := by rfl'
example : (superSet handlers 1 child.prototype key (.big 17) (.ref 9) withGetter).map
    (fun o => (o.result, privateFind o.heap 9 0)) = some (.ok (), some (.field (.big 17))) := by rfl'
example : ordinarySetPrototypeOf 8 parent.prototype (some child.prototype) linked =
    ret false linked := by rfl'

-- Replacing the constructor's prototype affects the next super() call
-- without altering the prototype selected by NewTarget.
private def redirected : Action Ref := do
  requireSet (ordinarySetPrototypeOf 8 child.ctor (some other.ctor))
  make
example : (redirected linked).map (fun o => ((o.heap 9).proto, (o.heap 9).privates, o.events)) =
    some (some child.prototype, [(3, .field (.big 3)), (2, .field (.big 2))],
      [.prototype child.ctor (some other.ctor), .privateAdd 9 3, .privateAdd 9 2]) := by rfl'

private def noParent := linkClass empty realm child .nullParent
example : (noParent child.prototype).proto = none ∧
    (noParent child.ctor).proto = some realm.functionPrototype := ⟨rfl, rfl⟩
example : make noParent = typeError noParent := by rfl'

end ECMA.Objects.ClassTests
