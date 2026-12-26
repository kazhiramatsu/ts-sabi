import ClosureApply
import ObjectClass

/- ECMA-262 (2025) §§10.1.13–14, 10.2.2, 10.2.5, 10.4.1.2,
   28.1.2. This constructor registry contains ordinary strict function
   declarations/expressions, arrows, and their bound forms. Methods,
   class constructors and proxy construction traps are not in this
   registry. The heap represents one realm. Fresh object references are
   disjoint from all live objects, including any allocated by getters. -/
namespace ECMA.Closures.Construct
open Objects

def constructible : Callable α → Bool
  | .direct f => f.kind == .strict
  | .bound _ target _ _ => constructible target

structure Plan (α : Type) where
  target : Ordinary α
  newTarget : Ref
  args : List Val

-- Only a bound function that is itself the current newTarget replaces
-- that reference. A separately specified constructor survives the step.
def resolve (newTarget : Ref) (args : List Val) : Callable α → Plan α
  | .direct f => ⟨f,newTarget,args⟩
  | .bound id target _ fixed =>
    resolve (if id = newTarget then target.id else newTarget) (fixed ++ args) target

def Plan.invocation (plan : Plan α) (fresh : Ref) : Invocation α :=
  ⟨plan.target,.ref fresh,plan.args⟩

def Plan.enter (plan : Plan α) (fresh : Ref) (store : Store) :=
  (plan.invocation fresh).enter store

-- The initially installed prototype is writable on a normal function.
-- Only the properties relevant to construction are represented here.
def makeConstructor (realm : ClassRealm) (fn proto : Ref) (h : Heap) : Heap :=
  let parent : Obj := {
    proto := some realm.objectPrototype
    props := [(constructorKey,⟨.data (.ref fn) true,false,true⟩)] }
  let function : Obj := {
    proto := some realm.functionPrototype
    props := [(prototypeKey,⟨.data (.ref proto) true,false,false⟩)] }
  put (put h proto parent) fn function

def checked (table : Registry α) (value : Val) : Option (Callable α) := do
  let .ok target := table.lookup value | none
  _root_.guard (constructible target)
  return target

-- Check target and explicit newTarget before any observable reads of
-- the array-like arguments. Omission and explicit undefined differ.
def select (table : Registry α) (value : Val) (explicit : Option Val) :
    Option (Callable α × Ref) := do
  let target ← checked table value
  let .ref id := value | none
  match explicit with
  | none => some (target,id)
  | some other =>
    let _ ← checked table other
    let .ref newTarget := other | none
    some (target,newTarget)

structure Host (α : Type) where
  realm : ClassRealm
  dispatch : Proxy.Dispatch
  execute : Plan α → Ref → Action Val

-- Reflect.construct requires an object, including for the zero-argument
-- case. Function.prototype.apply has a different nullish shortcut.
def arguments (d : Proxy.Dispatch) : Val → Action (List Val)
  | .ref p => applyArgs d (.ref p)
  | .prim _ => typeError

def parent (realm : ClassRealm) : Val → Ref
  | .ref p => p
  | .prim _ => realm.objectPrototype

def allocate (fresh proto : Ref) : Action Unit := fun h =>
  some ⟨put h fresh {proto := some proto},.ok (),[]⟩

def returned (fresh : Ref) : Val → Ref
  | .ref p => p
  | .prim _ => fresh

def evaluate (host : Host α) (fresh : Ref) (plan : Plan α) (prototype : Val) : Action Ref := do
  allocate fresh (parent host.realm prototype)
  emit (.call plan.target.id (.ref fresh) plan.args)
  let value ← host.execute plan fresh
  ret (returned fresh value)

def perform (host : Host α) (fresh : Ref) (plan : Plan α) : Action Ref := do
  let proto ← host.dispatch.get plan.newTarget prototypeKey (.ref plan.newTarget)
  evaluate host fresh plan proto

def reflect (table : Registry α) (host : Host α) (fresh : Ref) (value array : Val)
    (explicit : Option Val) : Action Ref := do
  let some (target,newTarget) := select table value explicit | typeError
  let args ← arguments host.dispatch array
  perform host fresh (resolve newTarget args target)

section
variable {f : Ordinary α} {target : Callable α} {table : Registry α} {host : Host α}
    {fresh nt : Ref} {value array : Val} {explicit : Option Val} {plan : Plan α}
    {h t : Heap} {events : List Objects.Event} {err : Abrupt} {args : List Val}

theorem bound_newTarget (id : Ref) (f : Callable α) (ignored : Val) (fixed args : List Val) :
    resolve id args (.bound id f ignored fixed) = resolve f.id (fixed ++ args) f := by
  simp [resolve]

theorem other_newTarget {id : Ref} (separate : id ≠ nt) (f : Callable α) (ignored : Val)
    (fixed args : List Val) :
    resolve nt args (.bound id f ignored fixed) = resolve nt (fixed ++ args) f := by
  simp [resolve,separate]

theorem double_bound (i j : Ref) (f : Callable α) (a b : Val) (xs ys zs : List Val) :
    resolve j zs (.bound j (.bound i f a xs) b ys) = resolve f.id (xs ++ ys ++ zs) f := by
  simp [resolve,Callable.id,List.append_assoc]

theorem resolve_strict (ok : constructible target = true) (nt : Ref) (args : List Val) :
    (resolve nt args target).target.kind = .strict := by
  induction target generalizing nt args with
  | direct f => simpa [constructible,resolve] using ok
  | bound _ _ _ _ ih => exact ih ok _ _

theorem constructed_this (ok : constructible target = true) (nt fresh : Ref)
    (args : List Val) (store : Store) :
    ((resolve nt args target).enter fresh store).scope.thisValue = .ref fresh :=
  strict_this (resolve_strict ok nt args) _ _ _

theorem ordinary_shape (realm : ClassRealm) (h : Heap) {fn proto : Ref} (ne : proto ≠ fn) :
    let s := makeConstructor realm fn proto h
    (s fn).own prototypeKey = some ⟨.data (.ref proto) true,false,false⟩ ∧
    (s proto).own constructorKey = some ⟨.data (.ref fn) true,false,true⟩ ∧
    (s fn).proto = some realm.functionPrototype ∧ (s proto).proto = some realm.objectPrototype := by
  simp [makeConstructor,Obj.own,ne]

theorem arrow_rejected (ok : table.lookup value = .ok (.direct f)) (arrow : f.kind = .arrow)
    (host : Host α) (fresh : Ref) (array : Val) (explicit : Option Val) :
    reflect table host fresh value array explicit = typeError := by
  simp [reflect,select,checked,ok,constructible,arrow,_root_.guard,failure]

theorem invalid_newTarget {other : Val} (bad : checked table other = none)
    (host : Host α) (fresh : Ref) (value array : Val) :
    reflect table host fresh value array (some other) = typeError := by
  cases value <;> simp [reflect,select,bad]

theorem nullish_list (d : Proxy.Dispatch) :
    arguments d .undef = typeError ∧ arguments d (.prim .null) = typeError := ⟨rfl,rfl⟩

theorem arguments_abrupt (selected : select table value explicit = some (target,nt))
    (bad : arguments host.dispatch array h = some ⟨t,.error err,events⟩) :
    reflect table host fresh value array explicit h = some ⟨t,.error err,events⟩ := by
  rw [reflect,selected]
  exact bind_error bad _

theorem prototype_abrupt
    (bad : host.dispatch.get plan.newTarget prototypeKey (.ref plan.newTarget) h =
      some ⟨t,.error err,events⟩) :
    perform host fresh plan h = some ⟨t,.error err,events⟩ := bind_error bad _

theorem body_abrupt {prototype : Val} (bad : host.execute plan fresh
    (put h fresh {proto := some (parent host.realm prototype)}) = some ⟨t,.error err,events⟩) :
    evaluate host fresh plan prototype h =
      some ⟨t,.error err,.call plan.target.id (.ref fresh) plan.args :: events⟩ := by
  simp [evaluate,Bind.bind,bindAction,allocate,emit,bad]

theorem body_return {prototype result : Val} (ok : host.execute plan fresh
    (put h fresh {proto := some (parent host.realm prototype)}) = some ⟨t,.ok result,events⟩) :
    evaluate host fresh plan prototype h =
      some ⟨t,.ok (returned fresh result),.call plan.target.id (.ref fresh) plan.args :: events⟩ := by
  simp [evaluate,Bind.bind,bindAction,allocate,emit,ok,ret]

theorem dense_reflect {p : Ref} {proto : Option Ref}
    (selected : select table value explicit = some (target,nt))
    (ordinary : host.dispatch = Proxy.ordinary hooks callable (fuel+1))
    (shape : h p = Dense.arrayObject proto args) (small : args.length < 4294967296) :
    reflect table host fresh value (.ref p) explicit h = perform host fresh (resolve nt args target) h := by
  have loaded : arguments host.dispatch (.ref p) h = some ⟨h,.ok args,[]⟩ := by
    rw [ordinary]
    exact dense_args _ _ _ shape small
  rw [reflect,selected]
  simp [Bind.bind,bindAction,loaded]
  cases perform host fresh (resolve nt args target) h <;> rfl

end
end ECMA.Closures.Construct
