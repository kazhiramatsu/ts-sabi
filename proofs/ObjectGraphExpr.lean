import ObjectGraphCore

/- A path is a finite sequence of property references. Its root is
   the object captured by the declaration. Every later field is
   looked up in the current heap, never cached across a mutation. -/
namespace ECMA.Objects.Graph
open Script (Linear input constant number)

-- Lexical bindings use a separate environment. A missing slot has
-- no value, so a read before declaration is never silently accepted.
abbrev Vars (α : Type) := Nat → Option α
abbrev Symbols := Vars (Point Linear)
def empty : Vars α := fun _ => none
def bindVar (env : Vars α) (id : Nat) (v : α) : Vars α :=
  fun n => if n = id then some v else env n
def concrete (x : Int) (env : Symbols) : Vars Val :=
  fun n => (env n).map (Point.eval (number x))

@[simp] theorem concrete_bind (x : Int) (env : Symbols) (id : Nat) (v : Point Linear) :
    concrete x (bindVar env id v) = bindVar (concrete x env) id (v.eval (number x)) := by
  funext n
  by_cases h : n = id <;> simp [concrete, bindVar, h]

inductive Path where
  | root (addr : Ref)
  | slot (id : Nat)
  | field (parent : Path) (k : Key)
  deriving DecidableEq, Repr

def Point.object : Point α → Option Ref
  | .ref r => some r
  | _ => none

def Point.scalar : Point α → Option α
  | .value n => some n
  | _ => none

def Path.point (s : Store) (env : Symbols) : Path → Option (Point Linear)
  | .root r => some (.ref r)
  | .slot id => env id
  | .field p k => do
    let r ← (← p.point s env).object
    (s r).fields.lookup k

def Path.address (s : Store) (env : Symbols) (path : Path) : Option Ref := path.point s env >>= Point.object
def Path.scalar (s : Store) (env : Symbols) (path : Path) : Option Linear := path.point s env >>= Point.scalar

def asRef : Val → Action Ref
  | .ref r => ret r
  | _ => unsupported

def Path.eval (vars : Vars Val) : Path → Action Val
  | .root r => ret (.ref r)
  | .slot id => match vars id with
    | some v => ret v
    | none => unsupported
  | .field p k => do
    let r ← asRef (← p.eval vars)
    get r k

def Path.receiver (vars : Vars Val) (path : Path) : Action Ref := path.eval vars >>= asRef
def Path.bigint (vars : Vars Val) (path : Path) : Action Int := path.eval vars >>= Script.requireBig

variable {s : Store} {env : Symbols} {path : Path} {r : Ref} {n : Linear} {v : Point Linear}

theorem Path.point_at (hit : path.point s env = some v) (x : Int) :
    path.eval (concrete x env) (heap s x) = some ⟨heap s x, .ok (v.eval (number x)), []⟩ := by
  induction path generalizing v with
  | root r => cases hit; rfl
  | slot id =>
    change env id = some v at hit
    simp [eval, concrete, hit, ret]
  | field p k ih =>
    obtain ⟨base, prior, rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨addr, ref, prop⟩ := Option.bind_eq_some_iff.mp rest
    cases base with
    | value => contradiction
    | ref r =>
      cases ref
      exact bind_ok (ys := []) (ih prior)
        (bind_ok (v := addr) (t := heap s x) (xs := []) (ys := []) rfl (get_value x prop))

theorem Path.address_at (hit : path.address s env = some r) (x : Int) :
    path.receiver (concrete x env) (heap s x) = some ⟨heap s x, .ok r, []⟩ := by
  obtain ⟨point, before, ref⟩ := Option.bind_eq_some_iff.mp hit
  cases point with
  | value => contradiction
  | ref addr =>
    cases ref
    exact bind_ok (ys := []) (point_at before x) rfl

theorem Path.scalar_at (hit : path.scalar s env = some n) (x : Int) :
    path.bigint (concrete x env) (heap s x) = some ⟨heap s x, .ok (number x n), []⟩ := by
  obtain ⟨point, before, scalar⟩ := Option.bind_eq_some_iff.mp hit
  cases point with
  | ref => contradiction
  | value val =>
    cases scalar
    exact bind_ok (ys := []) (point_at before x) rfl

def numeric (s : Store) (env : Symbols) : Script.Expr Path → Option Linear
  | .input => some input
  | .arg => some (constant 0)
  | .lit v => some (constant v)
  | .read p => p.scalar s env
  | .add a b => do return (← numeric s env a).add (← numeric s env b)
  | .sub a b => do return (← numeric s env a).sub (← numeric s env b)
  | .scale k a => do return (← numeric s env a).scale k

theorem numeric_at {e : Script.Expr Path} (ok : numeric s env e = some n) (x : Int) :
    e.eval x 0 (Path.bigint (concrete x env)) (heap s x) = some ⟨heap s x, .ok (number x n), []⟩ := by
  induction e generalizing n with
  | input | arg | lit =>
    cases ok
    simp [Script.Expr.eval, ret]
  | read p => exact Path.scalar_at ok x
  | add a b l r | sub a b l r =>
    obtain ⟨u, hu, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v, hv, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp only [Script.Expr.eval, Script.number_add, Script.number_sub]
    exact bind_ok (ys := []) (l hu) (bind_ok (ys := []) (r hv) rfl)
  | scale k a ih =>
    obtain ⟨u, hu, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    rw [Script.number_scale]
    exact bind_ok (ys := []) (ih hu) rfl

inductive Term where
  | path (p : Path)
  | arith (e : Script.Expr Path)
  | branch (positive : Bool) (left right : Path) (yes no : Term)
  deriving DecidableEq, Repr

def Term.reduce (s : Store) (env : Symbols) : Term → Option (Point Linear)
  | .path p => p.point s env
  | .arith e => do return .value (← numeric s env e)
  | .branch positive l r yes no => do
    let a ← l.address s env
    let b ← r.address s env
    if (a == b) == positive then yes.reduce s env else no.reduce s env

def Term.eval (x : Int) (vars : Vars Val) : Term → Action Val
  | .path p => p.eval vars
  | .arith e => do return .big (← e.eval x 0 (Path.bigint vars))
  | .branch positive l r yes no => do
    let a ← l.eval vars
    let b ← r.eval vars
    if a.same b == positive then yes.eval x vars else no.eval x vars

theorem Path.ref_at (hit : path.address s env = some r) (x : Int) :
    path.eval (concrete x env) (heap s x) = some ⟨heap s x, .ok (.ref r), []⟩ := by
  obtain ⟨point, before, ref⟩ := Option.bind_eq_some_iff.mp hit
  cases point with
  | value => contradiction
  | ref addr =>
    cases ref
    exact point_at before x

theorem Term.at_input {e : Term} (ok : e.reduce s env = some v) (x : Int) :
    e.eval x (concrete x env) (heap s x) = some ⟨heap s x, .ok (v.eval (number x)), []⟩ := by
  induction e with
  | path p => exact Path.point_at ok x
  | arith e =>
    obtain ⟨n, good, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact bind_ok (ys := []) (numeric_at good x) rfl
  | branch positive l r yes no a b =>
    obtain ⟨i, left, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨j, right, choose⟩ := Option.bind_eq_some_iff.mp rest
    apply bind_ok (ys := []) (Path.ref_at left x)
    apply bind_ok (ys := []) (Path.ref_at right x)
    by_cases same : ((i == j) == positive) = true
    · rw [ite_eq_left same] at choose
      rw [ite_eq_left (show ((Val.ref i).same (.ref j) == positive) = true from same)]
      exact a choose
    · rw [ite_eq_right same] at choose
      rw [ite_eq_right (show ¬((Val.ref i).same (.ref j) == positive) = true from same)]
      exact b choose

end ECMA.Objects.Graph
