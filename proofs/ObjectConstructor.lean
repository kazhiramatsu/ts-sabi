import ObjectLocalSpec

/- Two explicit constructors in a closed module. For the native class
   target, parameter properties yield an own undefined field at instance
   initialization and a separate assignment in the constructor body.
   The base constructor uses the derived NewTarget. The derived fields
   are initialized only after the base constructor returns normally.
   ECMA-262 (2025), §§7.3.33, 10.2.2, 13.3.7 and 15.7. -/
namespace ECMA.Objects.Construction
open Source
open Classes (Sign parent derived realm key baseBrand childBrand)
open Locals (noHooks)

structure Program where
  baseName : Ident
  childName : Ident
  baseField : Ident
  childField : Ident
  name : Ident
  input : Ident
  initial : Int
  offsetOp : Sign
  offset : Int
  early : Bool
  forwarded : Locals.Expr
  update : Sign
  combine : Sign
  first : Locals.Expr
  second : Locals.Expr
  deriving DecidableEq

def Program.seed (p : Program) (x : Int) := p.forwarded.eval (p.first.eval x 0) 0
def Program.step (p : Program) (x : Int) := p.second.eval x 0
def Program.base (p : Program) (x : Int) := p.offsetOp.apply (p.seed x) p.offset
def Program.delta (p : Program) (x : Int) := p.update.apply (p.base x) (p.step x)
def Program.result (p : Program) (x : Int) := p.combine.apply (p.base x) (p.delta x)

def seedKey : Key := .str [115,101,101,100]
def stepKey : Key := .str [115,116,101,112]
def self := Val.ref 8

def Program.names (p : Program) : PrivateScope × PrivateScope :=
  (⟨0, [p.baseField.map UInt16.ofNat]⟩, ⟨1, [p.childField.map UInt16.ofNat]⟩)

theorem Program.lexical (p : Program) :
    resolvePrivate [p.names.1] (p.baseField.map UInt16.ofNat) = some baseBrand ∧
    resolvePrivate [p.names.2] (p.childField.map UInt16.ofNat) = some childBrand ∧
    baseBrand ≠ childBrand := by
  refine ⟨?_, ?_, Classes.distinct_brands.2.2⟩
  · rw [resolvePrivate_here [] (by simp [names])]
    simp [names, PrivateScope.name, baseBrand, Classes.baseScope]
  · rw [resolvePrivate_here [] (by simp [names])]
    simp [names, PrivateScope.name, childBrand, Classes.childScope, Classes.baseScope,
      PrivateScope.limit]

private def publicField (v : Val) : Descriptor := ⟨.data v true, true, true⟩

private def install (s : Heap) (cls : ClassRefs) (fn : Ref) : Heap :=
  put s cls.prototype ((s cls.prototype).define key ⟨.data (.ref fn) true, false, true⟩)

private def publish (cls : ClassRefs) (fn : Ref) : Action Unit :=
  fun s => some ⟨install s cls fn, .ok (), []⟩

def classes : Action Unit := do
  let _ ← defineClass noHooks realm parent .base [] []
  publish parent 6
  let _ ← defineClass noHooks realm derived (.subclass parent) [] []
  publish derived 7

def linked (s : Heap) :=
  let t := install (linkClass s realm parent .base) parent 6
  install (linkClass t realm derived (.subclass parent)) derived 7

theorem class_definition (s : Heap) : classes s = some ⟨linked s, .ok (), []⟩ := by rfl'

def baseMethods : Hooks
  | 6, receiver, [] => privateGet noHooks receiver baseBrand
  | _, _, _ => unsupported

def superValue (receiver : Val) : Action Val := do
  let .ref method ← superGet baseMethods 1 derived.prototype key receiver | typeError
  call baseMethods method receiver []

def Program.methods (p : Program) : Hooks
  | 7, receiver, [] => do
    let .prim (.big a) ← superValue receiver | unsupported
    let .prim (.big b) ← privateGet noHooks receiver childBrand | unsupported
    ret (.big (p.combine.apply a b))
  | fn, receiver, args => baseMethods fn receiver args

def Program.value (p : Program) : Action Val := do
  let .ref method ← ordinaryGet p.methods 2 8 key self | typeError
  call p.methods method self []

private def field (k : Key) : Action Unit := do
  let s ← current
  commit 8 ((s 8).define k (publicField .undef)) (.define 8 k .undef)

private def write (k : Key) (v : Int) : Action Unit :=
  requireSet (ordinarySet noHooks 1 8 k (.big v) self)

-- The base field declarations run before the synthetic parameter
-- assignment. The subsequent virtual call is deliberately optional.
def Program.baseConstructor (p : Program) (seed : Int) : Action Unit := do
  field seedKey
  privateAdd 8 baseBrand (.field (.big p.initial))
  write seedKey seed
  let .prim (.big n) ← ordinaryGet noHooks 1 8 seedKey self | unsupported
  privateSet noHooks self baseBrand (.big (p.offsetOp.apply n p.offset))
  if p.early then
    let _ ← p.value
    ret ()
  else ret ()

-- super.value() runs during the private field initializer, when the
-- public step property exists but its parameter has not been assigned.
def instanceFields : Action Unit := do
  field stepKey
  let v ← superValue self
  privateAdd 8 childBrand (.field v)

def Program.childConstructor (p : Program) (step : Int) : Action Unit := do
  instanceFields
  write stepKey step
  let .prim (.big before) ← privateGet noHooks self childBrand | unsupported
  let .prim (.big n) ← ordinaryGet noHooks 1 8 stepKey self | unsupported
  privateSet noHooks self childBrand (.big (p.update.apply before n))

def Program.construct (p : Program) (x : Int) : Action Unit := do
  classes
  let first := p.first.eval x 0
  let second := p.second.eval x 0
  let s ← current
  let some superCtor := (s derived.ctor).proto | typeError
  if superCtor ≠ parent.ctor then unsupported else do
    let seed := p.forwarded.eval first 0
    (fun t => p.baseConstructor seed (newInstance t 8 derived) : Action Unit)
    p.childConstructor second

def Program.invoke (p : Program) (x : Int) : Action Val := do
  p.construct x
  p.value

private def baseObject (seed : Val) (base : Option Int) : Obj := {
  proto := some derived.prototype
  props := [(seedKey, publicField seed)]
  privates := base.toList.map fun v => (baseBrand, .field (.big v)) }

private def childObject (seed base : Int) (step : Val) (delta : Option Int) : Obj := {
  proto := some derived.prototype
  props := [(seedKey, publicField (.big seed)), (stepKey, publicField step)]
  privates := (baseBrand, .field (.big base)) ::
    (delta.toList.map fun v => (childBrand, .field (.big v))) }

def Program.parentHeap (p : Program) (s : Heap) (x : Int) : Heap :=
  let a := newInstance (linked s) 8 derived
  let b := put a 8 (baseObject .undef none)
  let c := put b 8 (baseObject .undef (some p.initial))
  let d := put c 8 (baseObject (.big (p.seed x)) (some p.initial))
  put d 8 (baseObject (.big (p.seed x)) (some (p.base x)))

def Program.fieldHeap (p : Program) (s : Heap) (x : Int) : Heap :=
  let start := p.parentHeap s x
  let obj := childObject (p.seed x) (p.base x)
  let t := put start 8 (obj .undef none)
  put t 8 (obj .undef (some (p.base x)))

def Program.childHeap (p : Program) (s : Heap) (x : Int) : Heap :=
  let obj := childObject (p.seed x) (p.base x) (.big (p.step x))
  let t := put (p.fieldHeap s x) 8 (obj (some (p.base x)))
  put t 8 (obj (some (p.delta x)))

def Program.parentLog (p : Program) (x : Int) :=
  [Event.define 8 seedKey .undef, .privateAdd 8 baseBrand,
    .define 8 seedKey (.big (p.seed x)), .privateSet 8 baseBrand (.big (p.base x))]

def Program.childLog (p : Program) (x : Int) :=
  [Event.define 8 stepKey .undef, .call 6 self [], .privateAdd 8 childBrand,
    .define 8 stepKey (.big (p.step x)), .privateSet 8 childBrand (.big (p.delta x))]

def dispatch := [Event.call 7 self [], .call 6 self []]

def Program.outcome (p : Program) (s : Heap) (x : Int) : Finish Val :=
  if p.early then
    ⟨p.parentHeap s x, .error (.error .typeError), p.parentLog x ++ dispatch⟩
  else
    ⟨p.childHeap s x, .ok (.big (p.result x)), p.parentLog x ++ p.childLog x ++ dispatch⟩

theorem Program.early_call (p : Program) (s : Heap) (x : Int) :
    let t := p.parentHeap s x
    (t 8).own stepKey = none ∧
    privateIn childBrand self t = ret false t ∧
    p.value t = some ⟨t, .error (.error .typeError), dispatch⟩ := by
  exact ⟨by rfl', by rfl', by rfl'⟩

theorem Program.before_assignment (p : Program) (s : Heap) (x : Int) :
    let t := p.fieldHeap s x
    instanceFields (p.parentHeap s x) = some ⟨t, .ok (),
      [.define 8 stepKey .undef, .call 6 self [], .privateAdd 8 childBrand]⟩ ∧
    (t 8).own stepKey = some (publicField .undef) ∧
    privateFind t 8 childBrand = some (.field (.big (p.base x))) := by
  exact ⟨by rfl', by rfl', by rfl'⟩

set_option maxRecDepth 24000 in
theorem Program.executed (p : Program) (s : Heap) (x : Int) :
    p.invoke x s = some (p.outcome s x) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, early, _, _, _, _, _⟩ := p
  cases early <;> rfl'

theorem Program.frame (p : Program) (s : Heap) (x : Int) :
    Locals.Frame s (p.outcome s x).heap := by
  intro i other
  have a2 : i ≠ parent.ctor := by rintro rfl; exact absurd other (by decide)
  have a3 : i ≠ parent.prototype := by rintro rfl; exact absurd other (by decide)
  have a4 : i ≠ derived.ctor := by rintro rfl; exact absurd other (by decide)
  have a5 : i ≠ derived.prototype := by rintro rfl; exact absurd other (by decide)
  have a8 : i ≠ 8 := by rintro rfl; exact absurd other (by decide)
  unfold outcome
  split <;> simp [childHeap, fieldHeap, parentHeap, newInstance, linked, install, linkClass,
    a2, a3, a4, a5, a8]

structure Observation where
  input : Int
  result : Option Int
  seed : Int
  base : Int
  step : Option Int
  delta : Option Int
  deriving DecidableEq, Repr

def Program.observe (p : Program) (x : Int) : Observation :=
  if p.early then ⟨x, none, p.seed x, p.base x, none, none⟩
  else ⟨x, some (p.result x), p.seed x, p.base x, some (p.step x), some (p.delta x)⟩

def extract (x : Int) (out : Finish Val) : Option Observation := do
  let result ← match out.result with
    | .ok (.prim (.big v)) => some (some v)
    | .error (.error .typeError) => some none
    | _ => none
  let some ⟨.data (.prim (.big seed)) true, true, true⟩ := (out.heap 8).own seedKey | none
  let some (.field (.prim (.big base))) := privateFind out.heap 8 baseBrand | none
  let step ← match (out.heap 8).own stepKey with
    | some ⟨.data (.prim (.big v)) true, true, true⟩ => some (some v)
    | none => some none
    | _ => none
  let delta ← match privateFind out.heap 8 childBrand with
    | some (.field (.prim (.big v))) => some (some v)
    | none => some none
    | _ => none
  return ⟨x, result, seed, base, step, delta⟩

theorem Program.extracted (p : Program) (s : Heap) (x : Int) :
    extract x (p.outcome s x) = some (p.observe x) := by
  unfold outcome observe
  cases p.early <;> rfl'

theorem Program.stopped (p : Program) (s : Heap) (x : Int) (early : p.early = true) :
    p.invoke x s = some ⟨p.parentHeap s x, .error (.error .typeError), p.parentLog x ++ dispatch⟩ ∧
    (p.parentHeap s x 8).own stepKey = none ∧
    privateFind (p.parentHeap s x) 8 childBrand = none := by
  rw [executed]
  simp only [outcome, early, ite_true]
  exact ⟨True.intro, by rfl', by rfl'⟩

end ECMA.Objects.Construction
