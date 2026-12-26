import ObjectLocal

/- Local class forms. Definitions are closed, default constructors have
   no arguments, and only a freshly allocated instance is touched.
   Both programs use exactly one class-scoped private identifier. -/
namespace ECMA.Objects.Locals
open Source
open Classes (key realm parent derived Sign)

def privateId : PrivateName := 0

theorem private_slot (field : Ident) :
    let label := field.map UInt16.ofNat
    resolvePrivate [⟨0, [label]⟩] label = some privateId := by
  dsimp only
  rw [resolvePrivate_here [] (by simp)]
  simp [PrivateScope.name, privateId]

private def publish (install : Heap → Heap) : Action Unit :=
  fun s => some ⟨install s, .ok (), []⟩

structure Accessor where
  className : Ident
  field : Ident
  initial : Int
  parameter : Ident
  setter : Expr
  localName : Ident
  argument : Expr
  deriving DecidableEq

def Accessor.methods (a : Accessor) : Hooks
  | 6, receiver, [] => privateGet noHooks receiver privateId
  | 7, receiver, [.prim (.big v)] => do
    privateSet noHooks receiver privateId (.big (a.setter.eval v 0))
    ret .undef
  | _, _, _ => unsupported

def Accessor.construct (a : Accessor) : Action Ref := do
  let code ← defineClass a.methods realm parent .base []
    (prepared [(privateId, .field (.big a.initial))])
  publish (fun s => Classes.install s parent.prototype 6 7)
  defaultConstruct a.methods (fun i => if i = parent.ctor then some code else none) 8 parent 1
    parent.ctor

def Accessor.invoke (a : Accessor) (x : Int) : Action Val := do
  let dst ← a.construct
  requireSet (ordinarySet a.methods 2 dst key (.big (a.argument.eval x 0)) (.ref dst))
  ordinaryGet a.methods 2 dst key (.ref dst)

def Accessor.expected (a : Accessor) (x : Int) := a.setter.eval (a.argument.eval x 0) 0

def Accessor.events (a : Accessor) (x : Int) :=
  [Event.privateAdd 8 privateId, .call 7 (.ref 8) [.big (a.argument.eval x 0)],
    .privateSet 8 privateId (.big (a.expected x)), .call 6 (.ref 8) []]

def Accessor.ready (a : Accessor) (s : Heap) :=
  let t := Classes.install (linkClass s realm parent .base) parent.prototype 6 7
  attachSlots (newInstance t 8 parent) 8 [(privateId, .field (.big a.initial))]

def Accessor.final (a : Accessor) (x : Int) (s : Heap) :=
  put (a.ready s) 8 {
    proto := some parent.prototype
    privates := [(privateId, .field (.big (a.expected x)))]}

theorem Accessor.initialized (a : Accessor) (s : Heap) :
    a.construct s = some ⟨a.ready s, .ok 8, [.privateAdd 8 privateId]⟩ := by rfl'

theorem Accessor.executed (a : Accessor) (x : Int) (s : Heap) :
    a.invoke x s = some ⟨a.final x s, .ok (.big (a.expected x)), a.events x⟩ := by rfl'

theorem Accessor.frame (a : Accessor) (x : Int) (s : Heap) : Frame s (a.final x s) := by
  intro i other
  have a2 : i ≠ parent.ctor := by rintro rfl; exact absurd other (by decide)
  have a3 : i ≠ parent.prototype := by rintro rfl; exact absurd other (by decide)
  have a8 : i ≠ 8 := by rintro rfl; exact absurd other (by decide)
  simp [final, ready, attachSlots, newInstance, Classes.install, linkClass, a2, a3, a8]

theorem Accessor.wrong_receiver (a : Accessor) (x : Int) (s : Heap) :
    let t := a.final x s
    a.methods 6 (.ref parent.prototype) [] t = typeError t ∧
    a.methods 7 (.ref parent.prototype) [.big x] t = typeError t := by
  exact ⟨by rfl', by rfl'⟩

inductive Forward where
  | empty
  | argument (baseParam childParam : Ident) (supplied : Expr)
  deriving DecidableEq

def Forward.args (x : Int) : Forward → List Val
  | .empty => []
  | .argument _ _ e => [.big (e.eval x 0)]

def Forward.argumentValue (x : Int) : Forward → Int
  | .empty => 0
  | .argument _ _ e => e.eval x 0

structure Derived where
  baseName : Ident
  childName : Ident
  field : Ident
  initial : Int
  method : Expr
  sign : Sign
  forward : Forward
  deriving DecidableEq

private def install (s : Heap) (prototype fn : Ref) : Heap :=
  put s prototype ((s prototype).define key ⟨.data (.ref fn) true, false, true⟩)

def Derived.baseMethods (d : Derived) : Hooks
  | 6, _, [] => ret (.big (d.method.eval 0 0))
  | 6, _, [.prim (.big v)] => ret (.big (d.method.eval v 0))
  | _, _, _ => unsupported

def Derived.methods (d : Derived) : Hooks
  | 7, receiver, args => do
    let .ref fn ← superGet d.baseMethods 1 derived.prototype key receiver | typeError
    let .prim (.big value) ← call d.baseMethods fn receiver args | unsupported
    let .prim (.big delta) ← privateGet noHooks receiver privateId | unsupported
    ret (.big (d.sign.apply value delta))
  | fn, receiver, args => d.baseMethods fn receiver args

def Derived.construct (d : Derived) : Action Ref := do
  let lower ← defineClass d.methods realm parent .base [] []
  publish (fun s => install s parent.prototype 6)
  let upper ← defineClass d.methods realm derived (.subclass parent) []
    (prepared [(privateId, .field (.big d.initial))])
  publish (fun s => install s derived.prototype 7)
  let ctors : Constructors := fun i =>
    if i = parent.ctor then some lower else if i = derived.ctor then some upper else none
  defaultConstruct d.methods ctors 8 derived 2 derived.ctor

def Derived.invoke (d : Derived) (x : Int) : Action Val := do
  let obj ← d.construct
  let .ref fn ← ordinaryGet d.methods 2 obj key (.ref obj) | typeError
  call d.methods fn (.ref obj) (d.forward.args x)

def Derived.expected (d : Derived) (x : Int) :=
  d.sign.apply (d.method.eval (d.forward.argumentValue x) 0) d.initial

def Derived.events (d : Derived) (x : Int) :=
  [Event.privateAdd 8 privateId, .call 7 (.ref 8) (d.forward.args x),
    .call 6 (.ref 8) (d.forward.args x)]

def Derived.ready (d : Derived) (s : Heap) :=
  let u := install (linkClass s realm parent .base) parent.prototype 6
  let t := install (linkClass u realm derived (.subclass parent)) derived.prototype 7
  attachSlots (newInstance t 8 derived) 8 [(privateId, .field (.big d.initial))]

theorem Derived.initialized (d : Derived) (s : Heap) :
    d.construct s = some ⟨d.ready s, .ok 8, [.privateAdd 8 privateId]⟩ := by rfl'

theorem Derived.executed (d : Derived) (x : Int) (s : Heap) :
    d.invoke x s = some ⟨d.ready s, .ok (.big (d.expected x)), d.events x⟩ := by
  obtain ⟨_, _, _, _, _, _, forwarding⟩ := d
  cases forwarding <;> rfl'

theorem Derived.frame (d : Derived) (s : Heap) : Frame s (d.ready s) := by
  intro i other
  have a2 : i ≠ parent.ctor := by rintro rfl; exact absurd other (by decide)
  have a3 : i ≠ parent.prototype := by rintro rfl; exact absurd other (by decide)
  have a4 : i ≠ derived.ctor := by rintro rfl; exact absurd other (by decide)
  have a5 : i ≠ derived.prototype := by rintro rfl; exact absurd other (by decide)
  have a8 : i ≠ 8 := by rintro rfl; exact absurd other (by decide)
  simp [ready, attachSlots, newInstance, install, linkClass, a2, a3, a4, a5, a8]

end ECMA.Objects.Locals
