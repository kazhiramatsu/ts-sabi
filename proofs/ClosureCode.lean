import ClosureApply
import AsyncRead

/- Strict functions, returned functions and arrow functions with bigint
   calculations and writes to lexically resolved cells. Calls share a
   store and function registry. An unsupported arithmetic operand gets
   no transition. A throw carries the store left by the preceding writes. -/
namespace ECMA.Closures
open Objects
open AsyncFunctions (Arithmetic Condition)

structure Assignment where
  name : Ident
  value : Arithmetic
  deriving DecidableEq

structure Local where
  name : Ident
  writable : Bool
  value : Arithmetic
  deriving DecidableEq

structure Lambda where
  kind : Mode
  params : List Ident
  writes : List Assignment
  result : Arithmetic
  throws : Bool
  deriving DecidableEq

structure Factory where
  name : Ident
  params : List Ident
  locals : List Local
  inner : Lambda
  deriving DecidableEq

inductive Definition where
  | scalar (writes : List Assignment) (result : Arithmetic) (raises : Bool)
  | produce (locals : List Local) (fn : Lambda)
  deriving DecidableEq

def Lambda.definition (f : Lambda) := Definition.scalar f.writes f.result f.throws

inductive Receiver where
  | omitted
  | undefined
  | null
  | value (expr : Arithmetic)
  deriving DecidableEq

inductive Method where
  | direct
  | call
  | apply
  | bind
  deriving DecidableEq

structure Link where
  method : Method
  receiver : Receiver
  args : List Arithmetic
  deriving DecidableEq

inductive Operator where
  | add | sub | mul
  deriving DecidableEq

def Operator.eval (x y : Int) : Operator → Int
  | .add => x + y
  | .sub => x - y
  | .mul => x * y

inductive Term where
  | scalar (value : Arithmetic)
  | read (name : Ident)
  | lambda (fn : Lambda)
  | invoke (target : Term) (link : Link)
  | combine (op : Operator) (left right : Term)
  deriving DecidableEq

inductive Script where
  | declare (name : Ident) (writable : Bool) (value : Term) (rest : Script)
  | assign (assignment : Assignment) (rest : Script)
  | ret (value : Term)
  deriving DecidableEq

structure File where
  factory : Option Factory
  name : Ident
  param : Ident
  script : Script
  postInput : Ident
  postResult : Ident
  post : Condition
  deriving DecidableEq

def Context.get (c : Context) (name : Ident) : Except Abrupt Val :=
  if name = Source.letters "this" then .ok c.scope.thisValue else c.store.read c.scope name

def Context.number (c : Context) (name : Ident) : Option Int :=
  match c.get name with
  | .ok (.prim (.big i)) => some i
  | _ => none

def Context.numbers (c : Context) : Effect.Store := fun name => (c.number name).getD 0

-- Perform the dynamic bigint checks before using integer arithmetic.
def Context.eval (c : Context) (expr : Arithmetic) : Option Int :=
  if expr.names.all (fun name => (c.number name).isSome) then some (expr.eval c.numbers) else none

theorem Context.eval_sound {c : Context} {expr : Arithmetic} {n : Int} (hit : c.eval expr = some n) :
    (∀ name ∈ expr.names, c.get name = .ok (.big (c.numbers name))) ∧
      Effect.Evaluates expr.names [] c.numbers expr.expr (.ok (.big n)) := by
  rw [eval] at hit
  split at hit
  · rename_i checked
    cases hit
    refine ⟨?_,Effect.evaluate_sound (expr.agrees _ (List.Subset.refl _))⟩
    intro name mem
    obtain ⟨y,got⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp checked name mem)
    rw [numbers,got]
    unfold number at got
    split at got <;> cases got
    assumption
  · contradiction

def Context.assign (c : Context) (op : Assignment) : Option Context := do
  let n ← c.eval op.value
  let .ok updated := c.store.write c.scope op.name (.big n) | none
  return {c with store := updated}

def Context.update (c : Context) : List Assignment → Option Context
  | [] => some c
  | op :: rest => do
    let next ← c.assign op
    next.update rest

def Context.locals (c : Context) : List Local → Option Context
  | [] => some c
  | decl :: rest => do
    let n ← c.eval decl.value
    (c.declare decl.name decl.writable (.big n)).locals rest

def Context.receiver (c : Context) : Receiver → Option Val
  | .omitted | .undefined => some .undef
  | .null => some (.prim .null)
  | .value expr => (c.eval expr).map Val.big

def Context.args (c : Context) : List Arithmetic → Option (List Val)
  | [] => some []
  | x :: xs => do
    let n ← c.eval x
    return .big n :: (← c.args xs)

theorem Context.args_length {c : Context} {exprs : List Arithmetic} {args : List Val}
    (ok : c.args exprs = some args) : args.length = exprs.length := by
  induction exprs generalizing args with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [Context.args] at ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,same,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    exact congrArg Nat.succ (ih same)

structure Call where
  site : Ref
  target : Ref
  method : Method
  receiver : Val
  args : List Val

structure Machine where
  ctx : Context := {}
  table : Registry Definition := {}
  trace : List Call := []

abbrev Step := Machine × Except Abrupt Val

def Machine.make (m : Machine) (fn : Lambda) : Step :=
  let table := m.table.define m.ctx.scope fn.kind fn.params fn.definition
  ({m with table},.ok (.ref m.table.fresh))

def Machine.call (m : Machine) (method : Method) (fn : Callable Definition) (thisArg : Val)
    (args : List Val) : Option Step := do
  let routed := fn.route thisArg args
  let frame := routed.enter m.ctx.store
  let record : Call := ⟨fn.id,routed.target.id,method,frame.scope.thisValue,routed.args⟩
  let caller := {m with trace := m.trace ++ [record]}
  match routed.target.body with
  | .produce locals inner =>
    let ready ← frame.locals locals
    let table := m.table.define ready.scope inner.kind inner.params inner.definition
    return ({caller with ctx.store := ready.store,table},.ok (.ref m.table.fresh))
  | .scalar writes result raises =>
    let ready ← frame.update writes
    let n ← ready.eval result
    let v := Val.big n
    return ({caller with ctx.store := ready.store},if raises then .error (.thrown v) else .ok v)

-- A dense tuple is private and read-only. apply_dense justifies
-- replacing its allocation and ordered Gets by the argument list.
def Machine.invoke (m : Machine) (target : Val) (link : Link) : Option Step := do
  let self ← m.ctx.receiver link.receiver
  let args ← m.ctx.args link.args
  let .ok fn := m.table.lookup target | return (m,.error (.error .typeError))
  match link.method with
  | .bind => return ({m with table := m.table.bind fn self args},.ok (.ref m.table.fresh))
  | .apply =>
    _root_.guard (args.length < 4294967296)
    m.call .apply fn self args
  | method => m.call method fn self args

def Term.run (m : Machine) : Term → Option Step
  | .scalar expr => do return (m,.ok (.big (← m.ctx.eval expr)))
  | .read name => some (m,m.ctx.get name)
  | .lambda fn => some (m.make fn)
  | .invoke target link => do
    let (next,value) ← target.run m
    match value with
    | .error e => return (next,.error e)
    | .ok fn => next.invoke fn link
  | .combine op left right => do
    let (afterL,l) ← left.run m
    let .ok a := l | return (afterL,l)
    let (afterR,r) ← right.run afterL
    let .ok b := r | return (afterR,r)
    let .prim (.big x) := a | none
    let .prim (.big y) := b | none
    return (afterR,.ok (.big (op.eval x y)))

def Script.run (m : Machine) : Script → Option Step
  | .ret value => value.run m
  | .assign op rest => do
    let ctx ← m.ctx.assign op
    rest.run {m with ctx}
  | .declare name writable value rest => do
    let (next,result) ← value.run m
    match result with
    | .ok v => rest.run {next with ctx := next.ctx.declare name writable v}
    | .error e => return (next,.error e)

def Factory.install (factory : Factory) : Machine :=
  let table : Registry Definition := {}
  let functions := table.define .module .strict factory.params (.produce factory.locals factory.inner)
  ⟨({} : Context).declare factory.name false (.ref table.fresh),functions,[]⟩

-- The export is called as a free function under strict module rules.
def File.enter (f : File) (x : Int) : Machine :=
  let m := match f.factory with
    | none => ({} : Machine)
    | some factory => factory.install
  let frame : Context := ⟨.receiver .undef m.ctx.scope,m.ctx.store⟩
  {m with ctx := frame.declare f.param true (.big x)}

def File.execute (f : File) (x : Int) := f.script.run (f.enter x)

end ECMA.Closures
