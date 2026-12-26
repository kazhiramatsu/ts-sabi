import ObjectReceiver

namespace ECMA.Objects.Receiver
open Source
open Locals (Affine)

structure Program where
  name : Ident
  input : Ident
  className : Ident
  field : Ident
  arg : Ident
  init : Locals.Expr
  actual : Locals.Expr
  getter : Get
  parent : Parent
  deriving DecidableEq

def Program.value (p : Program) (x : Int) := p.init.eval (p.actual.eval x 0) 0
def Program.invoke (p : Program) (x : Int) (through : Bool) :=
  Receiver.invoke (p.value x) (p.getter.choice through) p.parent
def Program.outcome (p : Program) (s : Heap) (x : Int) (through : Bool) :=
  Receiver.outcome s (p.value x) (p.getter.choice through) p.parent

theorem Program.lexical (p : Program) :
    resolvePrivate [⟨0, [p.field.map UInt16.ofNat]⟩] (p.field.map UInt16.ofNat) = some 0 := by
  rw [resolvePrivate_here [] (by simp)]
  simp [PrivateScope.name]

structure Observation where
  input : Int
  through : Bool
  value : Option Int
  target : Int
  same : Bool
  owns : Bool
  deriving DecidableEq, Repr

def Program.observe (p : Program) (x : Int) (through : Bool) : Observation :=
  let value := if (p.getter.choice through).getD true then none else some (p.value x)
  ⟨x, through, value, p.value x, p.parent.same, false⟩

-- Observe the four properties by ordinary reads on the actual result.
private def read (s : Heap) (r : Ref) (k : Key) : Option Val := do
  let .ok v := (← ordinaryGet Locals.noHooks 1 r k (.ref r) s).result | none
  some v

def extract (x : Int) (through : Bool) (out : Finish Ref) : Option Observation := do
  let .ok r := out.result | none
  let value ← match ← read out.heap r Classes.key with
    | .prim .undef => some none
    | .prim (.big n) => some (some n)
    | _ => none
  let .prim (.big actual) ← read out.heap r targetKey | none
  let .prim (.bool isInstance) ← read out.heap r Factory.sameKey | none
  let .prim (.bool branded) ← read out.heap r Factory.ownsKey | none
  return ⟨x, through, value, actual, isInstance, branded⟩

theorem Program.extracted (p : Program) (s : Heap) (x : Int) (through : Bool) :
    extract x through (p.outcome s x through) = some (p.observe x through) := by
  unfold outcome Receiver.outcome observe result recovered
  split <;> rfl'

theorem Program.executed (p : Program) {s : Heap} (ok : Locals.Realm s)
    (x : Int) (through : Bool) :
    p.invoke x through s = some (p.outcome s x through) ∧
    extract x through (p.outcome s x through) = some (p.observe x through) ∧
    (∀ r, r ∉ [2,3,7,8,9,12] → (p.outcome s x through).heap r = s r) :=
  ⟨invoked ok _ _ _, p.extracted s x through, frame _ _ _ _⟩

structure Postcondition where
  target : Locals.Expr
  same : Bool
  owns : Bool
  yes : Option Locals.Expr
  no : Option Locals.Expr
  deriving DecidableEq

structure File where
  program : Program
  spec : Postcondition
  deriving DecidableEq

def File.name (f : File) := f.program.name
def File.expect (f : File) (through : Bool) := if through then f.spec.yes else f.spec.no

def File.holds (f : File) (o : Observation) :=
  o.target == f.spec.target.eval o.input 0 && o.same == f.spec.same &&
  o.owns == f.spec.owns && o.value == (f.expect o.through).map (fun e => e.eval o.input 0)

def File.counterexample (f : File) :=
  [f.program.observe 0 false, f.program.observe 0 true,
    f.program.observe 1 false, f.program.observe 1 true].find? fun o => !f.holds o

def File.verify (f : File) := f.counterexample.isNone

private theorem argument : Affine (fun x => x) := fun _ => by simp
private theorem zero : Affine (fun _ => 0) := fun _ => by simp

theorem Program.affine (p : Program) : Affine p.value :=
  p.init.affine (p.actual.affine argument zero) zero

private theorem Program.matches {p : Program} {e : Locals.Expr}
    (atZero : p.value 0 = e.eval 0 0) (atOne : p.value 1 = e.eval 1 0) (x : Int) :
    p.value x = e.eval x 0 := by
  rw [p.affine x, atZero, atOne]
  exact (e.affine argument zero x).symm

theorem File.complete (f : File) (through : Bool)
    (atZero : f.holds (f.program.observe 0 through) = true)
    (atOne : f.holds (f.program.observe 1 through) = true) (x : Int) :
    f.holds (f.program.observe x through) = true := by
  simp only [holds, Program.observe, Bool.and_eq_true, beq_iff_eq] at *
  refine ⟨⟨⟨Program.matches atZero.1.1.1 atOne.1.1.1 x, atZero.1.1.2⟩, atZero.1.2⟩, ?_⟩
  have left := atZero.2
  have right := atOne.2
  cases he : f.expect through <;> cases hg : (f.program.getter.choice through).getD true <;>
    simp [he, hg] at left right ⊢
  exact Program.matches left right x

theorem File.verify_iff (f : File) :
    f.verify = true ↔ ∀ x through, f.holds (f.program.observe x through) = true := by
  simp only [verify, counterexample, Option.isNone_iff_eq_none, List.find?_eq_none,
    Bool.not_eq_true', Bool.not_eq_false]
  constructor
  · intro ok x through
    cases through <;> exact f.complete _ (ok _ (by simp)) (ok _ (by simp)) x
  · intro all o member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> exact all _ _

theorem File.counterexample_correct {f : File} {o : Observation}
    (hit : f.counterexample = some o) :
    o = f.program.observe o.input o.through ∧ f.holds o = false := by
  refine ⟨?_, by simpa using List.find?_some hit⟩
  have member := List.mem_of_find?_eq_some hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> rfl

end ECMA.Objects.Receiver
