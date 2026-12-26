import NamespacePolynomial
import EffectRead

namespace ECMA.Namespaces
open Source

/- Scope keys list enclosing objects from the innermost out. Member
   chains in expressions retain their ordinary left-to-right order.
   After each initializer has run, calls inspect the resulting immutable
   bindings. The host supplies primitive bigints, starts with unmodified
   intrinsic prototypes and does not mutate exported objects. No function
   body inspects this, arguments, globals or a prototype. Class declarations
   here have static methods only. -/
abbrev Scope := List Ident

mutual
  inductive Expr where
    | literal (n : Int)
    | variable (name : Ident)
    | binary (op : Operator) (left right : Expr)
    | call (path : List Ident) (args : Arguments)
    deriving DecidableEq, Repr

  inductive Arguments where
    | nil
    | cons (a : Expr) (tail : Arguments)
    deriving DecidableEq, Repr
end

def Arguments.length : Arguments → Nat
  | .nil => 0
  | .cons _ rest => rest.length + 1

structure Function where
  params : List Ident
  -- A contract's final formal appears only on the left of strict
  -- equality. Its body below denotes the expected value on the right.
  result : Option Ident
  body : Expr
  deriving DecidableEq, Repr

structure Entry where
  scope : Scope
  name : Ident
  exported : Bool
  fn : Option Function
  classSide : Bool
  blocks : List Nat
  deriving DecidableEq, Repr

abbrev Table := List Entry

def Entry.key (e : Entry) : Scope := e.name :: e.scope

def Entry.qualified (e : Entry) : Ident := List.intercalate [46] e.key.reverse

def lookup (t : Table) (scope : Scope) (name : Ident) :=
  t.find? fun e => e.key == name :: scope

def lexical (t : Table) (name : Ident) : Scope → Option Entry
  | [] => lookup t [] name
  | k :: rest => (lookup t (k :: rest) name).or (lexical t name rest)

def member (t : Table) (e : Entry) (name : Ident) : Option Entry := do
  _root_.guard e.fn.isNone
  let child ← lookup t e.key name
  _root_.guard child.exported
  return child

def target (t : Table) (scope : Scope) (params : List Ident) (path : List Ident) :
    Option Entry := do
  let root :: tail := path | none
  _root_.guard (!params.contains root)
  let obj ← lexical t root scope
  tail.foldlM (member t) obj

def resolve (t : Table) (scope : Scope) (params : List Ident) (path : List Ident) :
    Option (Scope × Function) := do
  let e ← target t scope params path
  let some f := e.fn | none
  _root_.guard f.result.isNone
  return (e.scope,f)

theorem lookup_here {t : Table} {scope : Scope} {name : Ident} {e : Entry}
    (h : lookup t scope name = some e) : e ∈ t ∧ e.key = name :: scope :=
  ⟨List.mem_of_find?_eq_some h,beq_iff_eq.mp
    (List.find?_some (p := fun (d : Entry) => d.key == name :: scope) h)⟩

theorem lexical_nearest {t : Table} {scope : Scope} {name : Ident} {e : Entry}
    (h : lookup t scope name = some e) : lexical t name scope = some e := by
  cases scope <;> simp [lexical,h]

theorem member_public {t : Table} {obj d : Entry} {n : Ident}
    (h : member t obj n = some d) :
    obj.fn = none ∧ d ∈ t ∧ d.key = n :: obj.key ∧ d.exported = true := by
  simp [member,_root_.guard,bind,Option.bind_eq_some_iff,failure] at h
  obtain ⟨space,found,visible⟩ := h
  exact ⟨space,(lookup_here found).1,(lookup_here found).2,visible⟩

theorem member_private {t : Table} {obj d : Entry} {n : Ident}
    (h : lookup t obj.key n = some d) (privateName : d.exported = false) :
    member t obj n = none := by
  unfold member
  cases obj.fn <;> simp [h,privateName,_root_.guard,failure]

theorem target_shadowed {t : Table} {scope : Scope} {params : List Ident} {root : Ident}
    (bound : root ∈ params) (tail : List Ident) :
    target t scope params (root :: tail) = none := by
  simp [target,bound,_root_.guard,failure]

/- One frame per pending operation. Calls resolve the callee first,
   evaluate each argument from left to right in the caller's lexical
   environment, then enter the callee with fresh formal bindings.
   There are no mutation operations in the expression language. -/
structure Env (α : Type) where
  scope : Scope
  params : List Ident
  values : List α

inductive Frame (α : Type) where
  | left (env : Env α) (op : Operator) (rhs : Expr)
  | right (op : Operator) (x : α)
  | args (env : Env α) (scope : Scope) (fn : Function) (doneRev : List α) (pending : Arguments)

inductive Machine (α : Type) where
  | enter (env : Env α) (e : Expr) (stack : List (Frame α))
  | leave (value : α) (stack : List (Frame α))

structure Arithmetic (α : Type) where
  literal : Int → α
  apply : Operator → α → α → Option α

def concrete : Arithmetic Int := ⟨id,fun op x y => some (op.apply x y)⟩

def step {α : Type} (ops : Arithmetic α) (t : Table) : Machine α → Option (Machine α)
  | .enter _ (.literal n) stack => some (.leave (ops.literal n) stack)
  | .enter env (.variable name) stack => do
      let x ← env.values[env.params.idxOf name]?
      return .leave x stack
  | .enter env (.binary op a b) stack => some (.enter env a (.left env op b :: stack))
  | .enter env (.call path args) stack => do
      let (scope, fn) ← resolve t env.scope env.params path
      _root_.guard (fn.params.length == args.length)
      match args with
      | .nil => return .enter ⟨scope,fn.params,[]⟩ fn.body stack
      | .cons a rest => return .enter env a (.args env scope fn [] rest :: stack)
  | .leave _ [] => none
  | .leave x (.left env op b :: stack) => some (.enter env b (.right op x :: stack))
  | .leave y (.right op x :: stack) => do return .leave (← ops.apply op x y) stack
  | .leave x (.args _ scope fn rev .nil :: stack) =>
      some (.enter ⟨scope,fn.params,(x :: rev).reverse⟩ fn.body stack)
  | .leave x (.args env scope fn rev (.cons a rest) :: stack) =>
      some (.enter env a (.args env scope fn (x :: rev) rest :: stack))

def completed {α : Type} : Machine α → Option α
  | .leave x [] => some x
  | _ => none

def run {α : Type} (ops : Arithmetic α) (t : Table) : Nat → Machine α → Option α
  | 0, s => completed s
  | n+1, s =>
    match completed s with
    | some x => some x
    | none => (step ops t s).bind (run ops t n)

def start {α : Type} (scope : Scope) (f : Function) (args : List α) : Machine α :=
  .enter ⟨scope,f.params,args⟩ f.body []

def Returns (t : Table) (scope : Scope) (f : Function) (args : List Int) (out : Int) : Prop :=
  ∃ n, run concrete t n (start scope f args) = some out

theorem run_more {α : Type} {ops : Arithmetic α} {t : Table} {s : Machine α}
    {n : Nat} {x : α} (ok : run ops t n s = some x) (extra : Nat) :
    run ops t (n + extra) s = some x := by
  induction n generalizing s with
  | zero =>
    rw [run] at ok
    rw [Nat.zero_add]
    cases extra <;> simp [run,ok]
  | succ n ih =>
    rw [run] at ok
    rw [Nat.succ_add,run]
    cases done : completed s with
    | some y =>
      rw [done] at ok
      exact ok
    | none =>
      rw [done] at ok
      obtain ⟨next,move,result⟩ := Option.bind_eq_some_iff.mp ok
      exact Option.bind_eq_some_iff.mpr ⟨next,move,ih result⟩

theorem Returns.unique {t : Table} {scope : Scope} {f : Function} {xs : List Int} {a b : Int}
    (ha : Returns t scope f xs a) (hb : Returns t scope f xs b) : a = b := by
  obtain ⟨n,left⟩ := ha
  obtain ⟨m,right⟩ := hb
  have h := run_more left m
  rw [Nat.add_comm,run_more right n] at h
  exact Option.some.inj h.symm

end ECMA.Namespaces
