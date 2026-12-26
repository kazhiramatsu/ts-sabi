import ObjectFactoryHistory

/- The specification includes getter equality, both self tests, and
   conditional assertions about any previously returned cell, in both
   directions. extract already checks both self tests. Boolean clauses
   are independent of bigint arguments. The affine equalities are
   decided completely by evaluation at 0 and 1. -/
namespace ECMA.Objects.Factory
open Locals (Affine)

structure Postcondition where
  expected : Locals.Expr
  same : Bool
  owns : Bool
  reverseSame : Bool
  reverseOwns : Bool
  deriving DecidableEq

structure File where
  program : Program
  spec : Postcondition
  deriving DecidableEq

def File.name (f : File) := f.program.name

def File.holds (f : File) (o : Observation) :=
  o.value == f.spec.expected.eval o.input 0 &&
  (!o.earlier || (o.same == f.spec.same && o.owns == f.spec.owns &&
    o.reverseSame == f.spec.reverseSame && o.reverseOwns == f.spec.reverseOwns))

def File.counterexample (f : File) :=
  [f.program.observe 0 false, f.program.observe 1 false, f.program.observe 0 true].find?
    fun o => !f.holds o

def File.verify (f : File) := f.counterexample.isNone

private theorem input_affine : Affine (fun x => x) := fun _ => by simp
private theorem zero_affine : Affine (fun _ => 0) := fun _ => by simp

theorem Program.affine (p : Program) : Affine p.value :=
  p.init.affine (p.actual.affine input_affine zero_affine) zero_affine

theorem File.complete (f : File)
    (atZero : f.holds (f.program.observe 0 false) = true)
    (atOne : f.holds (f.program.observe 1 false) = true)
    (again : f.holds (f.program.observe 0 true) = true)
    (x : Int) (earlier : Bool) : f.holds (f.program.observe x earlier) = true := by
  simp [holds, Program.observe] at atZero atOne again
  have value : f.program.value x = f.spec.expected.eval x 0 := by
    rw [f.program.affine x, atZero, atOne]
    exact (f.spec.expected.affine input_affine zero_affine x).symm
  cases earlier <;> simp [holds, Program.observe, value]
  exact again.2

theorem File.verify_iff (f : File) :
    f.verify = true ↔ ∀ x earlier, f.holds (f.program.observe x earlier) = true := by
  simp only [verify, counterexample, Option.isNone_iff_eq_none, List.find?_eq_none,
    Bool.not_eq_true', Bool.not_eq_false]
  constructor
  · intro yes
    exact f.complete (yes _ (by simp)) (yes _ (by simp)) (yes _ (by simp))
  · intro all o member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact all _ _

theorem File.counterexample_correct {f : File} {o : Observation}
    (hit : f.counterexample = some o) :
    o = f.program.observe o.input o.earlier ∧ f.holds o = false := by
  refine ⟨?_, by simpa using List.find?_some hit⟩
  have member := List.mem_of_find?_eq_some hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> rfl

-- The universal quantifier ranges over actual runs and any choice of
-- prior result. A failing witness needs at most two calls.
def inputs (x : Int) (earlier : Bool) := if earlier then [0, x] else [x]
def index (earlier : Bool) := if earlier then 1 else 0
def prior (earlier : Bool) := if earlier then some 0 else none

theorem inputs_at (x : Int) (earlier : Bool) :
    (inputs x earlier)[index earlier]? = some x := by
  cases earlier <;> rfl

theorem prior_ok (earlier : Bool) : Prior (index earlier) (prior earlier) := by
  cases earlier
  · exact True.intro
  · exact Nat.lt_succ_self _

def Satisfies (f : File) (s : Heap) (xs : List Int) :=
  ∀ (i : Nat) (x : Int) (earlier : Option Nat), xs[i]? = some x → Prior i earlier →
    Live f.program (f.program.outcome s xs).heap i x ∧
    extract (f.program.outcome s xs).heap x i earlier =
      some (f.program.observe x earlier.isSome) ∧
    f.holds (f.program.observe x earlier.isSome) = true

theorem File.satisfies_iff (f : File) :
    f.verify = true ↔ ∀ s, Locals.Realm s → ∀ xs, Satisfies f s xs := by
  rw [f.verify_iff]
  constructor
  · intro all s ok xs i x earlier found allowed
    exact ⟨(f.program.retained ok xs found).2,
      f.program.observed ok xs found allowed, all x earlier.isSome⟩
  · intro yes x earlier
    have good := yes (fun _ => {}) rfl (inputs x earlier) (index earlier) x (prior earlier)
      (inputs_at x earlier) (prior_ok earlier)
    cases earlier <;> exact good.2.2

end ECMA.Objects.Factory
