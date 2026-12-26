import ObjectClassRead

/- Explicit predicates for the two-class operation in ObjectClassRead.
   Post-state observations are supplied to a pure predicate. The program
   itself never gains a means of bypassing the private name checks. -/
namespace ECMA.Objects.Classes.Spec

structure Observation where
  input : Int
  result : Int
  baseValue : Int
  childValue : Int
  calls : String
  deriving DecidableEq, Repr

private def methodName : Event → Option String
  | .call 6 _ _ => some "base.get"
  | .call 7 _ _ => some "base.set"
  | .call 8 _ _ => some "child.get"
  | .call 9 _ _ => some "child.set"
  | .call .. => some "unknown"
  | _ => none

def callLog (events : List Event) := String.intercalate "," (events.filterMap methodName)

def observe (program : Classes.File) (x : Int) : Observation :=
  ⟨x, program.expected x, program.stored x, program.shift, callLog (program.events x)⟩

def extract (input : Int) (out : Finish Val) : Option Observation := do
  let .ok (.prim (.big result)) := out.result | none
  let some (.field (.prim (.big base))) := privateFind out.heap instanceRef baseBrand | none
  let some (.field (.prim (.big child))) := privateFind out.heap instanceRef childBrand | none
  return ⟨input, result, base, child, callLog out.events⟩

def finish (p : Classes.File) (s : Heap) (x : Int) : Finish Val :=
  ⟨p.after s x, .ok (.big (p.expected x)), p.events x⟩

theorem observed (p : Classes.File) (s : Heap) (x : Int) :
    p.invoke x s = some (finish p s x) ∧
    extract x (finish p s x) = some (observe p x) := ⟨p.correct x s, by rfl'⟩

set_option maxRecDepth 16000 in
theorem calls (p : Classes.File) (x : Int) :
    (observe p x).calls = if p.change.isSome then
      "child.get,base.get,child.set,base.set,child.get,base.get"
    else "child.set,base.set,child.get,base.get" := by
  simp only [observe, Classes.File.events]
  cases p.change <;> rfl'

inductive Expr where
  | input | result | baseValue | childValue
  | literal (n : Int)
  | add (left right : Expr)
  | sub (left right : Expr)
  | scale (factor : Int) (arg : Expr)
  deriving DecidableEq

def Expr.eval (o : Observation) : Expr → Int
  | .input => o.input
  | .result => o.result
  | .baseValue => o.baseValue
  | .childValue => o.childValue
  | .literal n => n
  | .add l r => l.eval o + r.eval o
  | .sub l r => l.eval o - r.eval o
  | .scale n arg => n * arg.eval o

-- Interpolation over the whole bigint domain, with no bound on the
-- inputs or intermediate values.
def Affine (f : Int → Int) := ∀ x, f x = f 0 + x * (f 1 - f 0)

private theorem constant (n : Int) : Affine (fun _ => n) := fun _ => by simp
private theorem variable_input : Affine (fun x => x) := fun _ => by simp

private theorem addition {f g : Int → Int} (left : Affine f) (right : Affine g) :
    Affine (fun x => f x + g x) := by
  intro x
  dsimp only
  rw [left x, right x]
  simp only [Int.mul_add, Int.mul_sub]
  omega

private theorem subtraction {f g : Int → Int} (left : Affine f) (right : Affine g) :
    Affine (fun x => f x - g x) := by
  intro x
  dsimp only
  rw [left x, right x]
  simp only [Int.mul_sub]
  omega

private theorem scaling {f : Int → Int} (factor : Int) (affine : Affine f) :
    Affine (fun x => factor * f x) := by
  intro x
  dsimp only
  rw [affine x, Int.mul_add, ← Int.mul_sub, Int.mul_left_comm factor x]

private theorem operation {f g : Int → Int} (sign : Sign) (left : Affine f) (right : Affine g) :
    Affine (fun x => sign.apply (f x) (g x)) := by
  cases sign with
  | add => exact addition left right
  | sub => exact subtraction left right

theorem expected_affine (p : Classes.File) : Affine p.expected := by
  change Affine (fun x => p.expected x)
  unfold Classes.File.expected
  cases p.change with
  | none => exact variable_input
  | some op => exact operation op (constant _) variable_input

theorem stored_affine (p : Classes.File) : Affine p.stored :=
  operation p.offset.inverse (expected_affine p) (constant p.shift)

theorem Expr.affine (expr : Expr) (p : Classes.File) :
    Affine (fun x => expr.eval (observe p x)) := by
  induction expr with
  | input => exact variable_input
  | result => exact expected_affine p
  | baseValue => exact stored_affine p
  | childValue | literal => exact constant _
  | add _ _ ih jh => exact addition ih jh
  | sub _ _ ih jh => exact subtraction ih jh
  | scale factor _ ih => exact scaling factor ih

-- A nonconstant affine function cannot be nonpositive everywhere.
-- For a negative intercept, a single step need not be enough. Pick
-- an input just beyond its magnitude, with the sign of the slope.
private def probe (a b : Int) := if 0 < a then 0 else if a < b then 1-a else a-1

theorem Affine.nonpositive {f : Int → Int} (aff : Affine f)
    (ok : f (probe (f 0) (f 1)) ≤ 0) : ∀ x, f x ≤ 0 := by
  unfold probe at ok
  split at ok
  · omega
  · split at ok
    · have lower := Int.mul_le_mul_of_nonneg_left
        (show 1 ≤ f 1 - f 0 by omega) (show 0 ≤ 1 - f 0 by omega)
      rw [Int.mul_one] at lower
      rw [aff (1 - f 0)] at ok
      omega
    · by_cases flat : f 0 = f 1
      · intro x
        rw [aff x, ← flat]
        simp
        omega
      · have lower := Int.mul_le_mul_of_nonpos_left
          (show f 0 - 1 ≤ 0 by omega) (show f 1 - f 0 ≤ -1 by omega)
        rw [Int.mul_neg, Int.mul_one] at lower
        rw [aff (f 0 - 1)] at ok
        omega

inductive Clause where
  | equal (difference : Expr)
  | atMost (difference : Expr)
  | trace (expected : String)
  deriving DecidableEq

def Clause.eval (o : Observation) : Clause → Bool
  | .equal d => d.eval o == 0
  | .atMost d => d.eval o ≤ 0
  | .trace expected => o.calls == expected

def Clause.input (p : Classes.File) : Clause → Int
  | .equal d => if d.eval (observe p 0) == 0 then 1 else 0
  | .atMost d => probe (d.eval (observe p 0)) (d.eval (observe p 1))
  | .trace _ => 0

theorem Clause.complete (clause : Clause) (p : Classes.File)
    (ok : clause.eval (observe p (clause.input p)) = true) :
    ∀ x, clause.eval (observe p x) = true := by
  cases clause with
  | trace => simp only [Clause.eval, calls] at *; exact fun _ => ok
  | equal d =>
    simp only [Clause.eval, input, beq_iff_eq] at *
    split at ok
    · rename_i zero
      intro x
      have formula := d.affine p x
      dsimp only at formula
      simpa [zero, ok] using formula
    · contradiction
  | atMost d =>
    simp only [Clause.eval, input, decide_eq_true_eq] at *
    exact (d.affine p).nonpositive (of_decide_eq_true ok)

structure File where
  program : Classes.File
  extended : Bool
  clauses : List Clause
  deriving DecidableEq

def File.name (f : File) := f.program.name
def File.holds (f : File) (o : Observation) := f.clauses.all (Clause.eval o)
def File.candidates (f : File) := f.clauses.map fun c => observe f.program (c.input f.program)
def File.counterexample (f : File) := f.candidates.find? (fun o => !f.holds o)
def File.verify (f : File) := f.counterexample.isNone

theorem File.verify_iff (f : File) :
    f.verify = true ↔ ∀ x, f.holds (observe f.program x) = true := by
  simp only [verify, counterexample, Option.isNone_iff_eq_none, List.find?_eq_none,
    Bool.not_eq_true', Bool.not_eq_false]
  constructor
  · intro all x
    refine List.all_eq_true.mpr fun clause mem => ?_
    have checked := all _ (List.mem_map.mpr ⟨clause, mem, rfl⟩)
    exact clause.complete _ (List.all_eq_true.mp checked clause mem) x
  · intro all obs mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    exact all _

theorem File.counterexample_correct {f : File} {o : Observation}
    (hit : f.counterexample = some o) :
    o = observe f.program o.input ∧ f.holds o = false := by
  have bad := List.find?_some hit
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
  exact ⟨rfl, by simpa using bad⟩

end ECMA.Objects.Classes.Spec
