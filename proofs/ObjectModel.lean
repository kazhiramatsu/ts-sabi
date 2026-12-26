import EcmaIntrinsics

/- ECMAScript 2025, §§6.1.7, 6.2, 7.3. References have identity; keys
   are UTF-16 strings or symbols. A heap maps live locations to records.
   Private names are identities allocated by the enclosing class, never
   property keys. An unmodelled operation has no completion. -/
namespace ECMA.Objects

abbrev Ref := Nat
abbrev PrivateName := Nat

inductive Key where
  | str (units : List UInt16)
  | sym (id : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive Val where
  | prim (v : Primitive.Value)
  | ref (id : Ref)
  deriving Inhabited

def Val.undef : Val := .prim .undef
def Val.big (n : Int) : Val := .prim (.big n)
def Val.bool (b : Bool) : Val := .prim (.bool b)

def Val.truth : Val → Bool
  | .prim v => truthy v
  | .ref _ => true

def Val.same : Val → Val → Bool
  | .prim x, .prim y => Intrinsic.same x y
  | .ref x, .ref y => x == y
  | _, _ => false

def Key.value : Key → Val
  | .str s => .prim (.str s)
  | .sym x => .prim (.sym x)

inductive Property where
  | data (value : Val) (writable : Bool)
  | accessor (getter setter : Option Ref)
  deriving Inhabited

structure Descriptor where
  kind : Property
  enumerable : Bool := true
  configurable : Bool := true
  deriving Inhabited

inductive Priv where
  | field (value : Val)
  | method (fn : Ref)
  | accessor (getter setter : Option Ref)
  deriving Inhabited

structure Obj where
  proto : Option Ref := none
  extensible : Bool := true
  props : List (Key × Descriptor) := []
  privates : List (PrivateName × Priv) := []
  deriving Inhabited

def Obj.own (o : Obj) (k : Key) := o.props.lookup k

abbrev Heap := Ref → Obj

def put (s : Heap) (x : Ref) (o : Obj) : Heap :=
  fun y => if y = x then o else s y

inductive Abrupt where
  | error (e : Error)
  | thrown (reason : Val)

inductive Event where
  | call (fn : Ref) (receiver : Val) (args : List Val)
  | define (target : Ref) (key : Key) (value : Val)
  | delete (target : Ref) (key : Key)
  | prototype (target : Ref) (parent : Option Ref)
  | privateAdd (target : Ref) (name : PrivateName)
  | privateSet (target : Ref) (name : PrivateName) (value : Val)
  | keys (source : Ref) (captured : List Key)
  | inspect (source : Ref) (key : Key)

structure Finish (α : Type) where
  heap : Heap
  result : Except Abrupt α
  events : List Event := []

def Action (α : Type) := Heap → Option (Finish α)

def ret (a : α) : Action α := fun s => some ⟨s, .ok a, []⟩
def abrupt (e : Abrupt) : Action α := fun s => some ⟨s, .error e, []⟩
def typeError : Action α := abrupt (.error .typeError)
def unsupported : Action α := fun _ => none

def bindAction (first : Action α) (next : α → Action β) : Action β := fun s => do
  let out ← first s
  match out.result with
  | .error e => some ⟨out.heap, .error e, out.events⟩
  | .ok a =>
    let rest ← next a out.heap
    some { rest with events := out.events ++ rest.events }

instance : Monad Action where
  pure := ret
  bind := bindAction

def current : Action Heap := fun s => some ⟨s, .ok s, []⟩
def emit (event : Event) : Action Unit := fun s => some ⟨s, .ok (), [event]⟩
def commit (x : Ref) (o : Obj) (event : Event) : Action Unit :=
  fun s => some ⟨put s x o, .ok (), [event]⟩

abbrev Hooks := Ref → Val → List Val → Action Val

def call (hooks : Hooks) (fn : Ref) (receiver : Val) (args : List Val) : Action Val := do
  emit (.call fn receiver args)
  hooks fn receiver args

theorem Val.same_iff {x y : Val} : x.same y = true ↔ x = y := by
  cases x with
  | ref => cases y <;> simp [Val.same]
  | prim p =>
    cases y with
    | ref => simp [Val.same]
    | prim q => cases p <;> cases q <;> simp [Val.same, Intrinsic.same, strict, JSNumber.same]

@[simp] theorem put_here (s : Heap) (x : Ref) (o : Obj) : put s x o x = o := by simp [put]

@[simp] theorem put_other {x y : Ref} (s : Heap) (o : Obj) (ne : y ≠ x) :
    put s x o y = s y := by simp [put, ne]

theorem bind_ok {first : Action α} {next : α → Action β} {s t u : Heap}
    {v : α} {r : Except Abrupt β} {xs ys : List Event}
    (a : first s = some ⟨t, .ok v, xs⟩) (b : next v t = some ⟨u, r, ys⟩) :
    (first >>= next) s = some ⟨u, r, xs ++ ys⟩ := by
  change bindAction first next s = _
  simp [bindAction, a, b]

theorem bind_error {first : Action α} {s t : Heap} {err : Abrupt} {xs : List Event}
    (a : first s = some ⟨t, .error err, xs⟩) (next : α → Action β) :
    (first >>= next) s = some ⟨t, .error err, xs⟩ := by
  change bindAction first next s = _
  simp [bindAction, a]

theorem call_result {h : Hooks} {f : Ref} {self : Val} {args : List Val} {s t : Heap}
    {r : Except Abrupt Val} {xs : List Event} (body : h f self args s = some ⟨t, r, xs⟩) :
    call h f self args s = some ⟨t, r, .call f self args :: xs⟩ :=
  bind_ok (v := ()) (xs := [.call f self args]) (t := s) (ys := xs) rfl body

end ECMA.Objects
