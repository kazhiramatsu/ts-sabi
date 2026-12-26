import ObjectProxy
import ObjectClassRead
import ObjectAssign

/- Function-local ordinary objects. Slots 2–5 are fresh and location 0
   represents the unmodified Object.prototype. No object escapes. The
   internal operations use the shared ordinary and proxy semantics. -/
namespace ECMA.Objects.Locals
open Source
open Classes (key)

-- 'input' is a lexical bigint argument, 'value' is either the verified
-- result or an own data property in a get trap.
inductive Expr where
  | input | value | lit (n : Int)
  | add (l r : Expr)
  | sub (l r : Expr)
  | scale (n : Int) (e : Expr)
  deriving DecidableEq

def Expr.eval (input value : Int) : Expr → Int
  | .input => input
  | .value => value
  | .lit n => n
  | .add l r => l.eval input value + r.eval input value
  | .sub l r => l.eval input value - r.eval input value
  | .scale n e => n * e.eval input value

def noHooks : Hooks := fun _ _ _ => unsupported

def cell (v : Option Int) : Obj :=
  {proto := some 0, props := match v with
    | none => []
    | some i => [(key, ⟨.data (.big i) true, true, true⟩)]}

private def create (ref : Ref) (obj : Obj) : Action Unit := fun s =>
  some ⟨put s ref obj, .ok (), []⟩

private def read : Val → Action Val
  | .ref i => ordinaryGet noHooks 2 i key (.ref i)
  | _ => unsupported

-- Both reads and lexical captures in a get trap are supported.
-- The target is a fresh, ordinary, writable own data cell. Reusing
-- its value for multiple occurrences is an inert operation.
private def trap (body : Expr) (x : Int) : Hooks
  | 5, _, [.ref target, _, _] => do
    let .prim (.big v) ← read (.ref target) | unsupported
    ret (.big (body.eval x v))
  | _, _, _ => unsupported

private def handler : Obj :=
  {proto := some 0, props := [(Proxy.getKey, ⟨.data (.ref 5) true, true, true⟩)]}

inductive Ordinary where
  | literal (binding : Option Ident) (term : Expr)
  | assign (target : Option Expr) (source : Expr)
  | change (binding : Option Ident) (own : Expr) (parent : Option Expr)
  | inheritValue (parent : Expr)
  | proxy (target : Expr) (parameter : Ident) (body : Expr)
  deriving DecidableEq

def Ordinary.expected (input : Int) : Ordinary → Int
  | .literal _ v | .assign _ v | .change _ v _ | .inheritValue v => v.eval input 0
  | .proxy v _ body => body.eval input (v.eval input 0)

def Ordinary.events (input : Int) : Ordinary → List Event
  | .literal .. => []
  | .assign _ term => [.keys 3 [key], .inspect 3 key, .define 2 key (.big (term.eval input 0))]
  | .change _ _ none => [.prototype 2 none]
  | .change _ _ (some _) | .inheritValue _ => [.prototype 2 (some 3)]
  | .proxy .. => [.call 5 (.ref 3) [.ref 2, key.value, .ref 4]]

private def rebase (target : Option Int) (parent : Option Int) : Action Val := do
  create 2 (cell target)
  let proto ← match parent with
    | none => ret none
    | some n => do
      create 3 (cell (some n))
      ret (some 3)
  let obj ← objectSetPrototypeOf 2 2 proto
  read obj

private def Ordinary.action (input : Int) : Ordinary → Action Val
  | .literal _ v => do
    create 2 (cell (some (v.eval input 0)))
    read (.ref 2)
  | .assign target source => do
    create 2 (cell (target.map (fun e => e.eval input 0)))
    create 3 (cell (some (source.eval input 0)))
    let obj ← objectAssign (ordinary noHooks 2) 2 [.ref 3]
    read obj
  | .change _ own parent =>
    rebase (some (own.eval input 0)) (parent.map fun e => e.eval input 0)
  | .inheritValue parent => rebase none (some (parent.eval input 0))
  | .proxy target _ body => do
    create 2 (cell (some (target.eval input 0)))
    create 3 handler
    let dispatch := Proxy.ordinary (trap body input) (· == 5) 2
    (Proxy.live 2 3).get dispatch key (.ref 4)

def Ordinary.invoke (o : Ordinary) (input : Int) : Action Val := o.action input

def Realm (s : Heap) := s 0 = {}

def Frame (s t : Heap) := ∀ i, i < 2 ∨ 8 < i → t i = s i

theorem Realm.fixed {s : Heap} (clean : Realm s) : put s 0 {} = s := by
  funext i
  by_cases zero : i = 0
  · subst i; exact (put_here ..).trans clean.symm
  · exact put_other _ _ zero

def Ordinary.final (input : Int) (s : Heap) : Ordinary → Heap
  | .literal _ v => put s 2 (cell (some (v.eval input 0)))
  | .assign target source =>
    let data := cell (some (source.eval input 0))
    put (put (put s 2 (cell (target.map fun e => e.eval input 0))) 3 data) 2 data
  | .change _ term none =>
    let data := cell (some (term.eval input 0))
    put (put s 2 data) 2 {data with proto := none}
  | .change _ term (some parent) =>
    let data := cell (some (term.eval input 0))
    let other := cell (some (parent.eval input 0))
    put (put (put s 2 data) 3 other) 2 {data with proto := some 3}
  | .inheritValue parent =>
    put (put (put s 2 (cell none)) 3 (cell (some (parent.eval input 0)))) 2
      {cell none with proto := some 3}
  | .proxy target _ _ => put (put s 2 (cell (some (target.eval input 0)))) 3 handler

set_option maxRecDepth 16000 in
theorem Ordinary.executed (o : Ordinary) (input : Int) (s : Heap) (clean : Realm s) :
    o.invoke input s =
      some ⟨o.final input s, .ok (.big (o.expected input)), o.events input⟩ := by
  rw [← clean.fixed]
  cases o with
  | assign target source => cases target <;> rfl'
  | change name term parent => cases parent <;> rfl'
  | literal | inheritValue | proxy => rfl'

theorem Ordinary.frame (o : Ordinary) (input : Int) (s : Heap) : Frame s (o.final input s) := by
  intro i outside
  have no2 : i ≠ 2 := by rintro rfl; exact absurd outside (by decide)
  have no3 : i ≠ 3 := by rintro rfl; exact absurd outside (by decide)
  cases o with
  | change _ _ parent => cases parent <;> simp [final, no2, no3]
  | _ => simp [final, no2, no3]

end ECMA.Objects.Locals
