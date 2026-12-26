import ObjectModel
import EcmaSyntax

/- ECMA-262 (2025) §§9.1.1.1, 9.1.1.3, 9.1.2, 9.4.4, 10.2.1.2.
   Strict module code with declarative bindings. A scope contains
   locations, so a closure can observe a later write to a captured
   binding. Object environments, eval and global scripts are excluded. -/
namespace ECMA.Closures
open Objects

abbrev Location := Nat

inductive Scope where
  | module
  | binding (name : Ident) (location : Location) (outer : Scope)
  | receiver (value : Val) (outer : Scope)

def Scope.find (name : Ident) : Scope → Option Location
  | .module => none
  | .binding label slot outer => if name = label then some slot else outer.find name
  | .receiver _ outer => outer.find name

def Scope.thisValue : Scope → Val
  | .module => .undef
  | .binding _ _ outer => outer.thisValue
  | .receiver v _ => v

structure Cell where
  writable : Bool
  value : Option Val

structure Store where
  cells : Location → Option Cell := fun _ => none
  fresh : Location := 0

def Store.put (s : Store) (atLoc : Location) (cell : Cell) : Store :=
  {s with cells := fun i => if i = atLoc then some cell else s.cells i}

def Store.add (s : Store) (writable : Bool) (value : Option Val) : Store :=
  {s.put s.fresh ⟨writable,value⟩ with fresh := s.fresh + 1}

def Store.initialize (s : Store) (slot : Location) (v : Val) : Option Store := do
  let some ⟨writable,none⟩ := s.cells slot | none
  return s.put slot ⟨writable,some v⟩

def Store.read (s : Store) (env : Scope) (name : Ident) : Except Abrupt Val := do
  let some slot := env.find name | throw (.error .referenceError)
  let some ⟨_,some v⟩ := s.cells slot | throw (.error .referenceError)
  return v

def Store.write (s : Store) (env : Scope) (name : Ident) (v : Val) : Except Abrupt Store := do
  let some slot := env.find name | throw (.error .referenceError)
  let some ⟨writable,some _⟩ := s.cells slot | throw (.error .referenceError)
  if !writable then throw (.error .typeError)
  return s.put slot ⟨true,some v⟩

structure Context where
  scope : Scope := .module
  store : Store := {}

def Context.declare (c : Context) (name : Ident) (writable : Bool) (v : Val) : Context :=
  ⟨.binding name c.store.fresh c.scope,c.store.add writable (some v)⟩

-- Simple, distinct formal parameters. Missing arguments bind undefined
-- and trailing actual arguments are not parameter bindings.
def Context.parameters (c : Context) : List Ident → List Val → Context
  | [], _ => c
  | name :: rest, [] => (c.declare name true .undef).parameters rest []
  | name :: rest, v :: vs => (c.declare name true v).parameters rest vs

section
variable {s : Store} {ctx : Context} {scope other : Scope} {a b : Ident}
    {i j : Location} {v old : Val} {writable : Bool}

theorem find_here (a : Ident) (i : Location) (outer : Scope) :
    (Scope.binding a i outer).find a = some i := by simp [Scope.find]

theorem find_outer (different : b ≠ a) (i : Location) (outer : Scope) :
    (Scope.binding a i outer).find b = outer.find b := by simp [Scope.find,different]

theorem Store.put_here (s : Store) (i : Location) (c : Cell) :
    (s.put i c).cells i = some c := by simp [put]

theorem Store.put_other (s : Store) (c : Cell) (different : j ≠ i) :
    (s.put i c).cells j = s.cells j := by simp [put,different]

theorem Store.tdz (scope : Scope) (s : Store) (name : Ident) (writable : Bool) (v : Val) :
    let localScope := Scope.binding name s.fresh scope
    let uninitialized := s.add writable none
    uninitialized.read localScope name = .error (.error .referenceError) ∧
    uninitialized.write localScope name v = .error (.error .referenceError) ∧
    ∃ ready, uninitialized.initialize s.fresh v = some ready ∧ ready.read localScope name = .ok v ∧
      ready.initialize s.fresh v = none := by
  dsimp only
  refine ⟨?_,?_,(s.add writable none).put s.fresh ⟨writable,some v⟩,?_,?_,?_⟩ <;>
    simp [Store.read,Store.write,Store.add,Store.initialize,Store.put,find_here] <;> rfl

theorem Context.declared (ctx : Context) (name : Ident) (writable : Bool) (v : Val) :
    let extended := ctx.declare name writable v
    extended.store.read extended.scope name = .ok v := by
  simp [declare,Store.add,Store.read,Store.put,find_here]
  rfl

theorem Context.immutable (ctx : Context) (name : Ident) (old v : Val) :
    let extended := ctx.declare name false old
    extended.store.write extended.scope name v = .error (.error .typeError) := by
  simp [declare,Store.add,Store.write,Store.put,find_here]
  rfl

theorem Context.preserves (hit : ctx.scope.find a = some i) (live : i < ctx.store.fresh)
    (other : Ident) (writable : Bool) (v : Val) :
    (ctx.declare other writable v).store.read ctx.scope a = ctx.store.read ctx.scope a := by
  simp [declare,Store.read,Store.add,Store.put,hit,Nat.ne_of_lt live]

theorem Store.shared (left : scope.find a = some i) (right : other.find b = some i)
    (mutableCell : s.cells i = some ⟨true,some old⟩) (v : Val) :
    ∃ changed, s.write scope a v = .ok changed ∧ changed.read other b = .ok v ∧
      changed.fresh = s.fresh ∧ ∀ j, j ≠ i → changed.cells j = s.cells j := by
  refine ⟨s.put i ⟨true,some v⟩,?_,?_,rfl,fun _ diff => s.put_other _ diff⟩
  · simp [write,left,mutableCell]; rfl
  · simp [read,right,put_here]; rfl

theorem Store.independent (left : scope.find a = some i) (right : other.find b = some j)
    (different : j ≠ i) (mutableCell : s.cells i = some ⟨true,some old⟩) (v : Val) :
    ∃ changed, s.write scope a v = .ok changed ∧ changed.read other b = s.read other b := by
  refine ⟨s.put i ⟨true,some v⟩,?_,?_⟩
  · simp [write,left,mutableCell]; rfl
  · simp [read,right,put_other _ _ different]

theorem Context.parameter_count (ctx : Context) (params : List Ident) (args : List Val) :
    (ctx.parameters params args).store.fresh = ctx.store.fresh + params.length := by
  induction params generalizing ctx args with
  | nil => simp [parameters]
  | cons _ _ ih =>
    cases args <;> rw [parameters,ih] <;> simp [declare,Store.add,Nat.add_assoc,Nat.add_comm 1]

theorem Context.parameter_this (ctx : Context) (params : List Ident) (args : List Val) :
    (ctx.parameters params args).scope.thisValue = ctx.scope.thisValue := by
  induction params generalizing ctx args with
  | nil => rfl
  | cons _ _ ih => cases args <;> rw [parameters,ih] <;> rfl

end
end ECMA.Closures
