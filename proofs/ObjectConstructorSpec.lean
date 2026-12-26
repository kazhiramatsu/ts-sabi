import ObjectConstructor

/- The contract can inspect normal return, TypeError, and both classes'
   initialized fields. A missing slot is distinguished from every bigint.
   Reachability of the error is determined by the base constructor body,
   independently of the argument. Every present value is affine. -/
namespace ECMA.Objects.Construction
open Source
open Locals (Affine)

private theorem constant (n : Int) : Affine (fun _ => n) := fun _ => by simp
private theorem argument : Affine (fun x => x) := fun _ => by simp

private theorem applySign {a b : Int → Int} (sign : Classes.Sign)
    (left : Affine a) (right : Affine b) : Affine (fun x => sign.apply (a x) (b x)) := by
  cases sign with
  | add => exact (Locals.Expr.add .input .value).affine left right
  | sub => exact (Locals.Expr.sub .input .value).affine left right

inductive Slot where
  | result | seed | base | step | delta
  deriving DecidableEq

def Slot.read (o : Observation) : Slot → Option Int
  | .result => o.result
  | .seed => some o.seed
  | .base => some o.base
  | .step => o.step
  | .delta => o.delta

def Slot.present (p : Program) : Slot → Bool
  | .seed | .base => true
  | _ => !p.early

def Slot.project (p : Program) : Slot → Int → Int
  | .result => p.result
  | .seed => p.seed
  | .base => p.base
  | .step => p.step
  | .delta => p.delta

theorem Slot.observed (slot : Slot) (p : Program) (x : Int) :
    slot.read (p.observe x) = if slot.present p then some (slot.project p x) else none := by
  unfold Program.observe
  cases slot <;> cases e : p.early <;> simp [read, present, e, project]

theorem Slot.affine (slot : Slot) (p : Program) : Affine (slot.project p) := by
  have seed : Affine p.seed := p.forwarded.affine
    (p.first.affine argument (constant 0)) (constant 0)
  have step : Affine p.step := p.second.affine argument (constant 0)
  have base : Affine p.base := applySign p.offsetOp seed (constant p.offset)
  have delta : Affine p.delta := applySign p.update base step
  cases slot with
  | result => exact applySign p.combine base delta
  | seed => exact seed
  | base => exact base
  | step => exact step
  | delta => exact delta

inductive Clause where
  | equal (slot : Slot) (expression : Locals.Expr)
  | missing (slot : Slot) (expected : Bool)
  deriving DecidableEq

def Clause.eval (o : Observation) : Clause → Bool
  | .equal slot e => slot.read o == some (e.eval o.input 0)
  | .missing slot b => (slot.read o).isNone == b

theorem Program.input_eq (p : Program) (x : Int) : (p.observe x).input = x := by
  unfold observe
  split <;> rfl

theorem Clause.complete (c : Clause) (p : Program)
    (atZero : c.eval (p.observe 0) = true) (atOne : c.eval (p.observe 1) = true) :
    ∀ x, c.eval (p.observe x) = true := by
  cases c with
  | missing slot expected =>
    simp only [eval, Slot.observed] at *
    cases h : slot.present p <;> rw [h] at atZero <;> exact fun _ => atZero
  | equal slot e =>
    simp only [eval, Slot.observed, Program.input_eq, beq_iff_eq] at *
    by_cases yes : slot.present p
    · simp only [yes, ite_true, Option.some.injEq] at *
      intro x
      have predicted := e.affine argument (constant 0) x
      rw [slot.affine p x, atZero, atOne]
      exact predicted.symm
    · simp [yes] at atZero

inductive Signature where
  | normal | completion | state
  deriving DecidableEq

structure File where
  program : Program
  signature : Signature
  clauses : List Clause
  deriving DecidableEq

def File.name (f : File) := f.program.name

def File.holds (f : File) (o : Observation) :=
  (f.signature != .normal || o.result.isSome) && f.clauses.all (Clause.eval o)

def File.counterexample (f : File) :=
  [f.program.observe 0, f.program.observe 1].find? fun o => !f.holds o

def File.verify (f : File) := f.counterexample.isNone

private theorem File.complete (f : File)
    (atZero : f.holds (f.program.observe 0) = true)
    (atOne : f.holds (f.program.observe 1) = true) (x : Int) :
    f.holds (f.program.observe x) = true := by
  simp only [holds, Bool.and_eq_true, List.all_eq_true] at *
  refine ⟨?_, fun c member => c.complete f.program (atZero.2 c member) (atOne.2 c member) x⟩
  have normal := atZero.1
  unfold Program.observe at normal ⊢
  split at normal <;> rename_i h <;> simp [h] at normal ⊢ <;> assumption

theorem File.verify_iff (f : File) :
    f.verify = true ↔ ∀ x, f.holds (f.program.observe x) = true := by
  simp only [verify, counterexample, Option.isNone_iff_eq_none, List.find?_eq_none,
    Bool.not_eq_true', Bool.not_eq_false]
  constructor
  · intro ok
    exact f.complete (ok _ (by simp)) (ok _ (by simp))
  · intro all o member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact all _

theorem File.counterexample_correct {f : File} {o : Observation}
    (hit : f.counterexample = some o) : o = f.program.observe o.input ∧ f.holds o = false := by
  have member := List.mem_of_find?_eq_some hit
  refine ⟨?_, by simpa using List.find?_some hit⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> rw [Program.input_eq]

end ECMA.Objects.Construction
