import ClosureEnvironment

/- ECMA-262 (2025) §§10.2.1, 10.4.1, 20.2.3.2–3. Function objects
   point to the lexical scope present at creation. A call supplies only
   its arguments, its receiver and the current store. The caller's own
   scope cannot enter the resolution chain. The default function
   prototype methods and length/name descriptors are intact. -/
namespace ECMA.Closures
open Objects

inductive Mode where
  | arrow
  | strict
  deriving DecidableEq

structure Ordinary (α : Type) where
  id : Ref
  kind : Mode
  captured : Scope
  params : List Ident
  body : α

inductive Callable (α : Type) where
  | direct (target : Ordinary α)
  | bound (id : Ref) (target : Callable α) (receiver : Val) (fixed : List Val)

def Callable.id : Callable α → Ref
  | .direct f => f.id
  | .bound id _ _ _ => id

def Callable.arity : Callable α → Nat
  | .direct f => f.params.length
  | .bound _ target _ args => target.arity - args.length

structure Invocation (α : Type) where
  target : Ordinary α
  receiver : Val
  args : List Val

def Callable.route (receiver : Val) (args : List Val) : Callable α → Invocation α
  | .direct f => ⟨f,receiver,args⟩
  | .bound _ target captured fixed => target.route captured (fixed ++ args)

def Invocation.scope (i : Invocation α) : Scope :=
  match i.target.kind with
  | .arrow => i.target.captured
  | .strict => .receiver i.receiver i.target.captured

def Invocation.enter (i : Invocation α) (store : Store) : Context :=
  Context.parameters ⟨i.scope,store⟩ i.target.params i.args

structure Registry (α : Type) where
  functions : Ref → Option (Callable α) := fun _ => none
  fresh : Ref := 1

def Registry.install (table : Registry α) (make : Ref → Callable α) : Registry α :=
  ⟨fun p => if p = table.fresh then some (make table.fresh) else table.functions p,table.fresh+1⟩

def Registry.define (table : Registry α) (scope : Scope) (kind : Mode) (params : List Ident)
    (body : α) : Registry α := table.install fun id => .direct ⟨id,kind,scope,params,body⟩

def Registry.bind (table : Registry α) (f : Callable α) (thisArg : Val) (fixed : List Val) :
    Registry α := table.install fun id => .bound id f thisArg fixed

def Registry.lookup (table : Registry α) : Val → Except Abrupt (Callable α)
  | .ref id => match table.functions id with
    | some f => .ok f
    | none => .error (.error .typeError)
  | .prim _ => .error (.error .typeError)

section
variable {α : Type} {f : Ordinary α} {target : Callable α} {r : Registry α}

theorem Registry.installed (r : Registry α) (make : Ref → Callable α) :
    (r.install make).lookup (.ref r.fresh) = .ok (make r.fresh) := by
  simp [install,lookup]

theorem Registry.preserved (r : Registry α) (make : Ref → Callable α) {p : Ref}
    (old : p < r.fresh) :
    (r.install make).lookup (.ref p) = r.lookup (.ref p) := by
  simp [install,lookup,Nat.ne_of_lt old]

theorem Registry.distinct (r : Registry α) (make : Ref → Callable α) :
    r.fresh ≠ (r.install make).fresh := Nat.ne_of_lt (Nat.lt_succ_self _)

theorem Registry.bound_call (r : Registry α) (f : Callable α) (first later : Val)
    (fixed args : List Val) :
    ∃ bound, (r.bind f first fixed).lookup (.ref r.fresh) = .ok bound ∧
      bound.id = r.fresh ∧ bound.arity = f.arity - fixed.length ∧
      bound.route later args = f.route first (fixed ++ args) :=
  ⟨_,r.installed (fun id => .bound id f first fixed),rfl,rfl,rfl⟩

theorem rebind (f : Callable α) (id₁ id₂ : Ref) (first second last : Val)
    (xs ys zs : List Val) :
    (Callable.bound id₂ (.bound id₁ f first xs) second ys).route last zs =
      f.route first (xs ++ ys ++ zs) := by simp [Callable.route,List.append_assoc]

theorem rebind_arity (f : Callable α) (id₁ id₂ : Ref) (first second : Val)
    (xs ys : List Val) :
    (Callable.bound id₂ (.bound id₁ f first xs) second ys).arity =
      f.arity - (xs.length + ys.length) := by simp [Callable.arity,Nat.sub_sub]

theorem arrow_this (arrow : f.kind = .arrow) (receiver : Val) (args : List Val) (store : Store) :
    (((Callable.direct f).route receiver args).enter store).scope.thisValue =
      f.captured.thisValue := by
  rw [Invocation.enter,Context.parameter_this]
  simp [Callable.route,Invocation.scope,arrow]

theorem strict_this (strict : f.kind = .strict) (receiver : Val) (args : List Val) (store : Store) :
    (((Callable.direct f).route receiver args).enter store).scope.thisValue = receiver := by
  rw [Invocation.enter,Context.parameter_this]
  simp [Callable.route,Invocation.scope,strict,Scope.thisValue]

theorem bound_arrow (arrow : f.kind = .arrow) (id : Ref) (assigned receiver : Val)
    (fixed args : List Val) (store : Store) :
    (((Callable.bound id (.direct f) assigned fixed).route receiver args).enter store).scope.thisValue =
      f.captured.thisValue := arrow_this arrow assigned (fixed ++ args) store

theorem bound_strict (strict : f.kind = .strict) (id : Ref) (assigned receiver : Val)
    (fixed args : List Val) (store : Store) :
    (((Callable.bound id (.direct f) assigned fixed).route receiver args).enter store).scope.thisValue =
      assigned := strict_this strict assigned (fixed ++ args) store

theorem Context.find_captured (ctx : Context) (name : Ident) (params : List Ident)
    (args : List Val) (free : name ∉ params) :
    (ctx.parameters params args).scope.find name = ctx.scope.find name := by
  induction params generalizing ctx args with
  | nil => rfl
  | cons label rest ih =>
    have different : name ≠ label := fun eq => free (List.mem_cons.mpr (.inl eq))
    have outside : name ∉ rest := fun mem => free (.tail _ mem)
    cases args <;> rw [parameters,ih _ _ outside] <;> exact find_outer different _ _

theorem Context.parameters_preserve (ctx : Context) (params : List Ident) (args : List Val)
    {i : Location} (earlier : i < ctx.store.fresh) :
    (ctx.parameters params args).store.cells i = ctx.store.cells i := by
  induction params generalizing ctx args with
  | nil => rfl
  | cons label rest ih =>
    cases args <;> rw [parameters,ih _ _ (Nat.lt_succ_of_lt earlier)]
    all_goals simp [declare,Store.add,Store.put,Nat.ne_of_lt earlier]

theorem Invocation.lexical (i : Invocation α) (store : Store) (name : Ident) {slot : Location}
    (free : name ∉ i.target.params) (atCreation : i.target.captured.find name = some slot)
    (live : slot < store.fresh) :
    (i.enter store).store.read (i.enter store).scope name = store.read i.target.captured name := by
  have found : i.scope.find name = some slot := by
    rw [scope]
    split <;> exact atCreation
  let ctx : Context := ⟨i.scope,store⟩
  have location : (i.enter store).scope.find name = some slot :=
    (ctx.find_captured name _ _ free).trans found
  simp only [Store.read,location,atCreation,show (i.enter store).store.cells slot = store.cells slot from
    ctx.parameters_preserve _ _ live]

end
end ECMA.Closures
