import ObjectStatic

/- Integer-linear equalities over a persistent counter and a fresh
   bigint argument. The three basis observations suffice for the full
   two-dimensional domain. They are all reachable after initialization. -/
namespace ECMA.Objects.Statics
open Source
open Classes (Sign)

inductive Expr where
  | initial | base | before | input | after | result | literal (n : Int)
  | add (l r : Expr) | sub (l r : Expr) | scale (factor : Int) (e : Expr)
  deriving DecidableEq

def Expr.eval (o : Observation) : Expr → Int
  | .initial => o.initial
  | .base => o.base
  | .before => o.before
  | .input => o.input
  | .after => o.after
  | .result => o.result
  | .literal n => n
  | .add l r => l.eval o + r.eval o
  | .sub l r => l.eval o - r.eval o
  | .scale n e => n * e.eval o

def Affine (f : Int → Int → Int) :=
  ∀ x y, f x y = f 0 0 + x * (f 1 0 - f 0 0) + y * (f 0 1 - f 0 0)

private theorem constant (z : Int) : Affine (fun _ _ => z) := fun _ _ => by simp
private theorem prior (i : Int) : Affine (fun x _ => i + x) := by
  intro x y
  dsimp only
  rw [show i + 1 - (i + 0) = 1 by omega]
  simp

private theorem argument : Affine (fun _ y => y) := fun _ _ => by simp

private theorem sum {f g : Int → Int → Int} (left : Affine f) (right : Affine g) :
    Affine (fun x y => f x y + g x y) := by
  intro x y
  dsimp only
  rw [left x y, right x y]
  simp only [Int.mul_add, Int.mul_sub]
  omega

private theorem difference {f g : Int → Int → Int} (left : Affine f) (right : Affine g) :
    Affine (fun x y => f x y - g x y) := by
  intro x y
  dsimp only
  rw [left x y, right x y]
  simp only [Int.mul_sub]
  omega

private theorem scaled {f : Int → Int → Int} (factor : Int) (affine : Affine f) :
    Affine (fun x y => factor * f x y) := by
  intro x y
  dsimp only
  rw [affine x y, Int.mul_add, Int.mul_add, ← Int.mul_sub, ← Int.mul_sub,
    Int.mul_left_comm factor x, Int.mul_left_comm factor y]

private theorem operation {f g : Int → Int → Int} (sign : Sign) (left : Affine f)
    (right : Affine g) : Affine (fun x y => sign.apply (f x y) (g x y)) := by
  cases sign
  · exact sum left right
  · exact difference left right

def Program.point (p : Program) (x input : Int) := p.observe (p.initial + x) input

theorem Expr.affine (e : Expr) (p : Program) : Affine (fun x input => e.eval (p.point x input)) := by
  have after := operation p.update (prior p.initial) argument
  induction e with
  | base | initial | literal => exact constant _
  | before => exact prior _
  | input => exact argument
  | after => exact after
  | result => exact operation p.combine after (constant p.base)
  | add _ _ ih jh => exact sum ih jh
  | sub _ _ ih jh => exact difference ih jh
  | scale n _ ih => exact scaled n ih

inductive Clause where
  | equal (difference : Expr)
  | brand (base expected : Bool)
  deriving DecidableEq

def Clause.eval (o : Observation) : Clause → Bool
  | .equal e => e.eval o == 0
  | .brand base expected => (if base then o.baseBrand else o.ownBrand) == expected

theorem Clause.complete (c : Clause) (p : Program)
    (center : c.eval (p.point 0 0) = true) (prior : c.eval (p.point 1 0) = true)
    (axis : c.eval (p.point 0 1) = true) (before input : Int) :
    c.eval (p.observe before input) = true := by
  cases c with
  | brand => exact center
  | equal e =>
    simp only [Clause.eval, beq_iff_eq] at *
    have eq := e.affine p (before - p.initial) input
    dsimp only at eq
    rw [center, prior, axis] at eq
    have shift : p.initial + (before - p.initial) = before := by omega
    simpa [Program.point, shift] using eq

structure File where
  program : Program
  clauses : List Clause
  deriving DecidableEq

def File.name (f : File) := f.program.name
def File.holds (f : File) (o : Observation) := f.clauses.all (Clause.eval o)
def File.points (f : File) := [f.program.point 0 0, f.program.point 1 0, f.program.point 0 1]
def File.counterexample (f : File) := f.points.find? fun o => !f.holds o
def File.verify (f : File) := f.counterexample.isNone

theorem File.verify_iff (f : File) :
    f.verify = true ↔ ∀ before input, f.holds (f.program.observe before input) = true := by
  simp only [verify, counterexample, Option.isNone_iff_eq_none, List.find?_eq_none,
    Bool.not_eq_true', Bool.not_eq_false]
  constructor
  · intro tests before input
    apply List.all_eq_true.mpr
    intro c mem
    apply c.complete
    · exact List.all_eq_true.mp (tests _ (by simp [points])) c mem
    · exact List.all_eq_true.mp (tests _ (by simp [points])) c mem
    · exact List.all_eq_true.mp (tests _ (by simp [points])) c mem
  · intro all o mem
    simp only [points, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact all _ _

theorem File.counterexample_correct {f : File} {o : Observation}
    (hit : f.counterexample = some o) :
    o = f.program.observe o.before o.input ∧ f.holds o = false := by
  have mem := List.mem_of_find?_eq_some hit
  refine ⟨?_, by simpa using List.find?_some hit⟩
  simp only [points, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> rfl

end ECMA.Objects.Statics
