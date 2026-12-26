import ObjectLocalClass

/- Shared specification checker. Every body in the local object
   language denotes a total affine function of the declared input.
   A no-argument declaration is checked as a constant function. -/
namespace ECMA.Objects.Locals
open Source

inductive Body where
  | ordinary (op : Ordinary)
  | accessor (op : Accessor)
  | derived (op : Derived)
  deriving DecidableEq

def Body.expected (x : Int) : Body → Int
  | .ordinary op => op.expected x
  | .accessor op => op.expected x
  | .derived op => op.expected x

def Body.invoke (x : Int) : Body → Action Val
  | .ordinary op => op.invoke x
  | .accessor op => op.invoke x
  | .derived op => op.invoke x

def Body.events (x : Int) : Body → List Event
  | .ordinary op => op.events x
  | .accessor op => op.events x
  | .derived op => op.events x

def Body.final (x : Int) (s : Heap) : Body → Heap
  | .ordinary op => op.final x s
  | .accessor op => op.final x s
  | .derived op => op.ready s

def Body.outcome (b : Body) (x : Int) (s : Heap) : Finish Val :=
  ⟨b.final x s, .ok (.big (b.expected x)), b.events x⟩

theorem Body.executed (b : Body) (x : Int) (s : Heap) (ok : Realm s) :
    b.invoke x s = some (b.outcome x s) ∧ Frame s (b.outcome x s).heap := by
  cases b with
  | ordinary op => exact ⟨op.executed x s ok, op.frame x s⟩
  | accessor op => exact ⟨op.executed x s, op.frame x s⟩
  | derived op => exact ⟨op.executed x s, op.frame s⟩

def Affine (f : Int → Int) := ∀ x, f x = f 0 + x * (f 1 - f 0)
private theorem constant (n : Int) : Affine (fun _ => n) := fun _ => by simp
private theorem argument : Affine (fun x => x) := fun _ => by simp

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

theorem Expr.affine (e : Expr) {f g : Int → Int} (left : Affine f) (right : Affine g) :
    Affine (fun x => e.eval (f x) (g x)) := by
  induction e with
  | input => exact left
  | value => exact right
  | lit n => exact constant n
  | add _ _ ih jh => exact addition ih jh
  | sub _ _ ih jh => exact subtraction ih jh
  | scale n _ ih => exact scaling n ih

theorem Body.affine (b : Body) {f : Int → Int} (arg : Affine f) :
    Affine (fun x => b.expected (f x)) := by
  cases b with
  | ordinary op =>
    cases op with
    | literal _ v | assign _ v | change _ v _ | inheritValue v =>
      exact v.affine arg (constant 0)
    | proxy v _ body => exact body.affine arg (v.affine arg (constant 0))
  | accessor op =>
    exact op.setter.affine (op.argument.affine arg (constant 0)) (constant 0)
  | derived op =>
    have supplied : Affine (fun x => op.forward.argumentValue (f x)) := by
      cases h : op.forward with
      | empty => exact constant 0
      | argument _ _ e => exact e.affine arg (constant 0)
    have lower := op.method.affine supplied (constant 0)
    simp only [expected, Derived.expected]
    cases op.sign
    · exact addition lower (constant op.initial)
    · exact subtraction lower (constant op.initial)

structure Observation where
  input : Int
  result : Int
  deriving DecidableEq, Repr

inductive Clause where
  | equal (delta : Expr)
  | atMost (delta : Expr)
  deriving DecidableEq

def Clause.eval (o : Observation) : Clause → Bool
  | .equal e => e.eval o.input o.result == 0
  | .atMost e => decide (e.eval o.input o.result ≤ 0)

structure File where
  name : Ident
  input : Option Ident
  body : Body
  clauses : List Clause
  deriving DecidableEq

def File.arg (f : File) (x : Int) := f.input.map (fun _ => x)
def File.normalize (f : File) (x : Int) := (f.arg x).getD 0

def File.observe (f : File) (x : Int) : Observation :=
  ⟨f.normalize x, f.body.expected (f.normalize x)⟩

def File.holds (f : File) (o : Observation) := f.clauses.all (Clause.eval o)

def File.difference (f : File) (e : Expr) (x : Int) :=
  e.eval (f.observe x).input (f.observe x).result

theorem File.linear (f : File) (e : Expr) : Affine (f.difference e) := by
  have first : Affine f.normalize := by
    unfold normalize arg
    cases f.input
    · exact constant 0
    · exact argument
  exact e.affine first (f.body.affine first)

-- A nonzero slope eventually turns positive in one direction.
-- Construct a violating input even for a very negative intercept.
private def beyond (a b : Int) := if 0 < a then 0 else if a < b then 1 - a else a - 1

private theorem nonpositive {f : Int → Int} (aff : Affine f)
    (ok : f (beyond (f 0) (f 1)) ≤ 0) : ∀ x, f x ≤ 0 := by
  unfold beyond at ok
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

def Clause.sample (f : File) : Clause → Int
  | .equal e => if f.difference e 0 == 0 then 1 else 0
  | .atMost e => beyond (f.difference e 0) (f.difference e 1)

theorem Clause.complete (c : Clause) (f : File)
    (good : c.eval (f.observe (c.sample f)) = true) :
    ∀ x, c.eval (f.observe x) = true := by
  cases c with
  | equal e =>
    change (f.difference e (if f.difference e 0 == 0 then 1 else 0) == 0) = true at good
    change ∀ x, (f.difference e x == 0) = true
    simp only [beq_iff_eq] at *
    split at good
    · rename_i zero
      intro x; rw [f.linear e x, good, zero]; simp
    · contradiction
  | atMost e =>
    simp only [eval, sample, decide_eq_true_eq] at *
    exact nonpositive (f.linear e) (of_decide_eq_true good)

def File.candidates (f : File) := f.clauses.map fun c => f.observe (c.sample f)
def File.counterexample (f : File) := f.candidates.find? fun o => !f.holds o
def File.verify (f : File) := f.counterexample.isNone

theorem File.verify_iff (f : File) :
    f.verify = true ↔ ∀ x, f.holds (f.observe x) = true := by
  simp only [verify, counterexample, Option.isNone_iff_eq_none, List.find?_eq_none,
    Bool.not_eq_true', Bool.not_eq_false]
  constructor
  · intro ok x
    apply List.all_eq_true.mpr
    intro c member
    have yes := ok _ (List.mem_map.mpr ⟨c, member, rfl⟩)
    exact c.complete f (List.all_eq_true.mp yes c member) x
  · intro all o member
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp member
    exact all _

theorem File.counterexample_correct {f : File} {o : Observation}
    (hit : f.counterexample = some o) :
    o = f.observe o.input ∧ f.holds o = false := by
  refine ⟨?_, by simpa using List.find?_some hit⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
  unfold observe normalize arg
  cases f.input <;> rfl

end ECMA.Objects.Locals
