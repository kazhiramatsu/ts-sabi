import ObjectClassRead

/- ECMA-262 (2025) §§7.3.26, 13.10 and 15.7. Static methods and
   accessors are installed on the constructors before static fields
   and blocks run in declaration order. The two lexical #n names are
   distinct. The closed module exposes only the entry function. -/
namespace ECMA.Objects.Statics
open Source
open Classes (Sign realm parent derived baseBrand childBrand)

structure Program where
  baseName : Ident
  childName : Ident
  candidate : Ident
  argument : Ident
  name : Ident
  input : Ident
  baseStart : Int
  baseSign : Sign
  offset : Int
  childStart : Int
  childSign : Sign
  update : Sign
  combine : Sign
  deriving DecidableEq

def Program.base (p : Program) := p.baseSign.apply p.baseStart p.offset
def Program.initial (p : Program) := p.childSign.apply p.childStart p.base
def Program.after (p : Program) (before input : Int) := p.update.apply before input
def Program.result (p : Program) (after : Int) := p.combine.apply after p.base

def hasKey : Key := .str [104,97,115]
def stepKey : Key := .str [115,116,101,112]
def baseRef := Val.ref parent.ctor
def selfRef := Val.ref derived.ctor

private def noHooks : Hooks := fun _ _ _ => unsupported

private def method (fn : Ref) : Descriptor := ⟨.data (.ref fn) true, false, true⟩

def publishBase (s : Heap) : Heap :=
  let obj := (s parent.ctor).define Classes.key ⟨.accessor (some 6) none, false, true⟩
  put s parent.ctor (obj.define hasKey (method 7))

def publishChild (s : Heap) : Heap :=
  put s derived.ctor ((s derived.ctor).define stepKey (method 8))

private def publish (install : Heap → Heap) : Action Unit :=
  fun s => some ⟨install s, .ok (), []⟩

-- All arithmetic in the admitted module operates on bigint values.
def calculate (sign : Sign) : Val → Val → Action Val
  | .prim (.big a), .prim (.big b) => ret (.big (sign.apply a b))
  | _, _ => unsupported

theorem calculate_binary (sign : Sign) (a b : Int) :
    binary sign.op (.big a) (.big b) = some (.ok (.big (sign.apply a b))) := by
  cases sign <;> rfl

private def applyMethod (hooks : Hooks) (fn receiver : Val) (args : List Val) : Action Val :=
  match fn with
  | .ref f => call hooks f receiver args
  | _ => typeError

-- The getter reads Base.#n lexically, even with a derived receiver.
def baseMethods : Hooks
  | 6, _, [] => privateGet noHooks baseRef baseBrand
  | 7, _, [candidate] => do return .bool (← privateIn baseBrand candidate)
  | _, _, _ => unsupported

private def change (obj : Val) (name : PrivateName) (op : Sign) (rhs : Action Val) :
    Action Unit := do
  let previous ← privateGet noHooks obj name
  let next ← calculate op previous (← rhs)
  privateSet noHooks obj name next

def Program.initialize (p : Program) : Action Unit := do
  let _ ← defineClass noHooks realm parent .base [] []
  publish publishBase
  privateAdd parent.ctor baseBrand (.field (.big p.baseStart))
  change baseRef baseBrand p.baseSign (ret (.big p.offset))
  let _ ← defineClass noHooks realm derived (.subclass parent) [] []
  publish publishChild
  privateAdd derived.ctor childBrand (.field (.big p.childStart))
  change selfRef childBrand p.childSign (superGet baseMethods 1 derived.ctor Classes.key selfRef)

def Program.step (p : Program) (receiver delta : Val) : Action Val := do
  let fn ← superGet baseMethods 1 derived.ctor hasKey receiver
  let inherited ← applyMethod baseMethods fn receiver [receiver]
  if inherited.truth then return .big 0
  if !(← privateIn childBrand receiver) then return .big 0
  change receiver childBrand p.update (ret delta)
  let current ← privateGet noHooks receiver childBrand
  let value ← superGet baseMethods 1 derived.ctor Classes.key receiver
  calculate p.combine current value

def Program.methods (p : Program) : Hooks
  | 8, receiver, [delta] => p.step receiver delta
  | fn, receiver, args => baseMethods fn receiver args

def Program.invoke (p : Program) (input : Int) : Action Val := do
  let fn ← ordinaryGet p.methods 1 derived.ctor stepKey selfRef
  applyMethod p.methods fn selfRef [.big input]

-- The module reserves fresh constructor and prototype references 2–5,
-- functions 6–8, and two fresh private names. All other cells survive.
def Program.prepared (p : Program) (s : Heap) : Heap :=
  let a := publishBase (linkClass s realm parent .base)
  let b := attachSlots a parent.ctor [(baseBrand, .field (.big p.baseStart))]
  let c := put b parent.ctor {b parent.ctor with privates := [(baseBrand, .field (.big p.base))]}
  let t := publishChild (linkClass c realm derived (.subclass parent))
  attachSlots t derived.ctor [(childBrand, .field (.big p.childStart))]

def replace (s : Heap) (v : Int) : Heap :=
  put s derived.ctor {s derived.ctor with privates := [(childBrand, .field (.big v))]}

def Program.state (p : Program) (s : Heap) (v : Int) := replace (p.prepared s) v

def Program.initEvents (p : Program) :=
  [Event.privateAdd parent.ctor baseBrand, .privateSet parent.ctor baseBrand (.big p.base),
   .privateAdd derived.ctor childBrand, .call 6 selfRef [],
   .privateSet derived.ctor childBrand (.big p.initial)]

def events (input after : Int) :=
  [Event.call 8 selfRef [.big input], .call 7 selfRef [selfRef],
   .privateSet derived.ctor childBrand (.big after), .call 6 selfRef []]

theorem Program.initialization (p : Program) (s : Heap) :
    p.initialize s = some ⟨p.state s p.initial, .ok (), p.initEvents⟩ := by rfl'

private theorem put_twice (s : Heap) (x : Ref) (a b : Obj) :
    put (put s x a) x b = put s x b := by
  funext y
  by_cases eq : y = x <;> simp [eq]

theorem Program.replacement (p : Program) (s : Heap) (v w : Int) :
    replace (p.state s v) w = p.state s w := by
  simp [state, replace, put_twice]

def Program.outcome (p : Program) (s : Heap) (before input : Int) : Finish Val :=
  let after := p.after before input
  ⟨p.state s after, .ok (.big (p.result after)), events input after⟩

theorem Program.invoked (p : Program) (s : Heap) (before input : Int) :
    p.invoke input (p.state s before) = some (p.outcome s before input) := by
  dsimp only [outcome]
  rw [← p.replacement s before (p.after before input)]
  rfl'

theorem Program.brands (p : Program) (s : Heap) (v : Int) :
    let t := p.state s v
    privateIn baseBrand baseRef t = ret true t ∧
    privateIn childBrand selfRef t = ret true t ∧
    privateIn baseBrand selfRef t = ret false t ∧
    privateIn childBrand baseRef t = ret false t ∧
    privateGet noHooks selfRef baseBrand t = typeError t ∧
    privateGet noHooks baseRef childBrand t = typeError t := by
  exact ⟨by rfl', by rfl', by rfl', by rfl', by rfl', by rfl'⟩

theorem Program.borrowed (p : Program) (s : Heap) (v input : Int) :
    let t := p.state s v
    p.step baseRef (.big input) t =
      some ⟨t, .ok (.big 0), [.call 7 baseRef [baseRef]]⟩ ∧
    p.step (.ref derived.prototype) (.big input) t =
      some ⟨t, .ok (.big 0), [.call 7 (.ref derived.prototype) [.ref derived.prototype]]⟩ ∧
    p.step .undef (.big input) t =
      some ⟨t, .error (.error .typeError), [.call 7 .undef [.undef]]⟩ := by
  exact ⟨by rfl', by rfl', by rfl'⟩

theorem Program.frame (p : Program) (s : Heap) (before input : Int) {i : Ref}
    (other : i ≠ derived.ctor) : (p.outcome s before input).heap i = p.state s before i := by
  simp [outcome, state, replace, other]

theorem Program.unrelated (p : Program) (s : Heap) (v : Int) {i : Ref}
    (a : i ≠ parent.ctor) (b : i ≠ parent.prototype)
    (c : i ≠ derived.ctor) (d : i ≠ derived.prototype) :
    p.state s v i = s i := by
  simp [state, replace, prepared, attachSlots, publishChild, publishBase, linkClass, a, b, c, d]

theorem Program.get_base (p : Program) (s : Heap) (v : Int) (receiver : Val) :
    ordinaryGet baseMethods 1 parent.ctor Classes.key receiver (p.state s v) =
      some ⟨p.state s v, .ok (.big p.base), [.call 6 receiver []]⟩ := by rfl'

theorem has_object (s : Heap) (receiver : Val) (x : Ref) :
    baseMethods 7 receiver [.ref x] s =
      ret (.bool (privateFind s x baseBrand).isSome) s := by rfl'

theorem has_primitive (s : Heap) (receiver : Val) (v : Primitive.Value) :
    baseMethods 7 receiver [.prim v] s = typeError s := by rfl'

structure Observation where
  initial : Int
  base : Int
  before : Int
  input : Int
  after : Int
  result : Int
  baseBrand : Bool
  ownBrand : Bool
  deriving DecidableEq, Repr

def Program.observe (p : Program) (before input : Int) : Observation :=
  let after := p.after before input
  ⟨p.initial, p.base, before, input, after, p.result after, false, true⟩

def extract (initial s : Heap) (input : Int) (out : Finish Val) : Option Observation := do
  let .ok (.prim (.big result)) := out.result | none
  let some (.field (.prim (.big first))) := privateFind initial derived.ctor childBrand | none
  let some (.field (.prim (.big base))) := privateFind out.heap parent.ctor baseBrand | none
  let some (.field (.prim (.big before))) := privateFind s derived.ctor childBrand | none
  let some (.field (.prim (.big after))) := privateFind out.heap derived.ctor childBrand | none
  return ⟨first, base, before, input, after, result,
    (privateFind s derived.ctor baseBrand).isSome, (privateFind s derived.ctor childBrand).isSome⟩

theorem Program.extracted (p : Program) (s : Heap) (before input : Int) :
    extract (p.state s p.initial) (p.state s before) input (p.outcome s before input) =
      some (p.observe before input) := by rfl'

-- Any bigint counter value is reachable with one call, without
-- resetting the module, regardless of the sign of the update.
def Program.seed (p : Program) (before : Int) : Int :=
  match p.update with
  | .add => before - p.initial
  | .sub => p.initial - before

theorem Program.reaches (p : Program) (before : Int) :
    p.after p.initial (p.seed before) = before := by
  unfold after seed
  cases p.update <;> simp [Sign.apply] <;> omega

theorem Program.seeded (p : Program) (s : Heap) (before : Int) :
    p.invoke (p.seed before) (p.state s p.initial) =
      some ⟨p.state s before, .ok (.big (p.result before)), events (p.seed before) before⟩ := by
  rw [p.invoked]
  simp only [outcome, p.reaches]

end ECMA.Objects.Statics
