import ObjectComputed

/- Contracts can refer to the total accumulated by assignment, the
   copied symbols, and the complete getter/setter call sequence. -/
namespace ECMA.Objects.Computed
open Source
open Locals (Affine)

private theorem constant (n : Int) : Affine (fun _ => n) := fun _ => by simp
private theorem variableInput : Affine (fun x => x) := fun _ => by simp
private theorem accumulate {f : Int → Int} (affine : Affine f) (factor value : Int) :
    Affine (fun x => f x * factor + value) := by
  have h := (Locals.Expr.add (.scale factor .input) (.lit value)).affine affine (constant 0)
  simpa [Locals.Expr.eval, Int.mul_comm factor] using h

theorem Program.total_affine (p : Program) : Affine p.total := by
  let a := p.start * p.factor + p.index
  let next (x : Int) := if p.enumerable then a * p.factor + x else a
  have affine : Affine next := by
    unfold next
    cases p.enumerable
    · exact constant _
    · exact (Locals.Expr.add .input .value).affine (constant _) variableInput
  unfold total
  cases p.firstLeft with
  | none => exact accumulate affine _ _
  | some l =>
    cases p.leftFirst
    · exact accumulate (accumulate affine _ _) _ _
    · exact accumulate (accumulate affine _ _) _ _

inductive Slot where
  | result | total | left | right
  deriving DecidableEq

def Slot.read (o : Observation) : Slot → Option Int
  | .result => some o.result
  | .total => some o.total
  | .left => o.left
  | .right => some o.right

def Slot.project (p : Program) : Slot → Int → Int
  | .result => fun x => p.total x + p.copiedLeft.getD 0 + p.right
  | .total => p.total
  | .left => fun _ => p.copiedLeft.getD 0
  | .right => fun _ => p.right

def Slot.present (p : Program) : Slot → Bool
  | .left => p.copiedLeft.isSome
  | _ => true

theorem Slot.observed (slot : Slot) (p : Program) (x : Int) :
    slot.read (p.observe x) = if slot.present p then some (slot.project p x) else none := by
  cases slot with
  | left =>
    suffices ∀ v : Option Int, v = if v.isSome then some (v.getD 0) else none from
      this p.copiedLeft
    intro v
    cases v <;> rfl
  | _ => rfl

theorem Slot.affine (slot : Slot) (p : Program) : Affine (slot.project p) := by
  cases slot with
  | result =>
    exact (Locals.Expr.add (.add .input (.lit (p.copiedLeft.getD 0))) (.lit p.right)).affine
      p.total_affine (constant 0)
  | total => exact p.total_affine
  | left | right => exact constant _

inductive Clause where
  | equal (slot : Slot) (rhs : Locals.Expr)
  | missing (yes : Bool)
  | calls (expected : String)
  deriving DecidableEq

def Clause.eval (o : Observation) : Clause → Bool
  | .equal slot e => slot.read o == some (e.eval o.input 0)
  | .missing yes => o.left.isNone == yes
  | .calls expected => o.calls == expected

theorem Clause.complete (c : Clause) (p : Program)
    (zero : c.eval (p.observe 0) = true)
    (one : c.eval (p.observe 1) = true) : ∀ x, c.eval (p.observe x) = true := by
  cases c with
  | missing | calls => exact fun _ => zero
  | equal slot e =>
    have input (x : Int) : (p.observe x).input = x := rfl
    simp only [eval, Slot.observed, input, beq_iff_eq] at *
    by_cases yes : slot.present p
    · simp only [yes, ite_true, Option.some.injEq] at *
      intro x
      rw [slot.affine p x, zero, one]
      exact (e.affine variableInput (constant 0) x).symm
    · simp [yes] at zero

structure File where
  leftDescription : List Nat
  rightDescription : List Nat
  name : Ident
  input : Ident
  program : Program
  extended : Bool
  clauses : List Clause
  deriving DecidableEq

def File.holds (f : File) (o : Observation) := f.clauses.all (Clause.eval o)
def File.counterexample (f : File) :=
  [f.program.observe 0, f.program.observe 1].find? fun o => !f.holds o
def File.verify (f : File) := f.counterexample.isNone

theorem File.verify_iff (f : File) :
    f.verify = true ↔ ∀ x, f.holds (f.program.observe x) = true := by
  simp only [verify, counterexample, Option.isNone_iff_eq_none, List.find?_eq_none,
    Bool.not_eq_true', Bool.not_eq_false]
  constructor
  · intro ok x
    apply List.all_eq_true.mpr
    intro c member
    have good (o : Observation) (h : o ∈ [f.program.observe 0, f.program.observe 1]) :=
      List.all_eq_true.mp (ok o h) c member
    exact c.complete f.program (good _ (by simp)) (good _ (by simp)) x
  · intro all o member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact all _

theorem File.counterexample_correct {f : File} {o : Observation}
    (hit : f.counterexample = some o) :
    o = f.program.observe o.input ∧ f.holds o = false := by
  have member := List.mem_of_find?_eq_some hit
  refine ⟨?_, by simpa using List.find?_some hit⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> rfl

end ECMA.Objects.Computed
