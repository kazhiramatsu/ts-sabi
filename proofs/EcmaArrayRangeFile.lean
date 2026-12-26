import EcmaArrayRangeDistinct
import EcmaArrayIndexedContract

namespace ECMA.Arrays.Sparse.RangeOps

-- The chain may begin either from a fresh spread or from an immediate
-- toReversed. In both forms subsequent mutations are private.
inductive Body where
  | spread (steps : List Step)
  | reversed (steps : List Step)
  deriving DecidableEq

def Body.steps : Body → List Step
  | .spread rest => rest
  | .reversed rest => .toReversed :: rest

def Body.run (b : Body) (xs : List Int) (c : Int) : Option Result :=
  (b.steps.mapM (Step.runtime c)).map fun methods =>
    let out := chain (copy xs) methods
    match b with
    | .spread _ => { out with original := copy xs, aliases := false }
    | .reversed _ => out

def Body.output (b : Body) (xs : List Int) (c : Int) :=
  (b.run xs c).bind fun out => if out.error.isSome then none else Dense.values out.active

theorem Body.independent (b : Body) (xs : List Int) (c : Int) :
    ∃ out, b.run xs c = some out ∧ out.original = copy xs ∧ out.aliases = false := by
  rw [run, runtime_methods, Option.map_some]
  cases b <;> exact ⟨_,rfl,rfl,rfl⟩

theorem Body.executes (b : Body) (xs : List Int) (valid : xs.length < NativeArray.limit) (c : Int) :
    b.output xs c = some (applySteps xs c b.steps) := by
  have eval := complete c b.steps valid
  simp only [output, run, runtime_methods, Option.map_some, Option.bind_some]
  simp only [execute, runtime_methods, bind, Option.bind] at eval
  cases b <;> exact eval

structure File where
  name : Ident
  array : Ident
  capture : Option Ident
  edit : Body
  postArray : Ident
  postCapture : Option Ident
  result : Ident
  expected : Ident
  spec : Body
  item : Ident
  index : Ident
  deriving DecidableEq

def File.pick (f : File) (c : Int) (n i : Nat) := pickAt c n f.edit.steps i

def File.expect (f : File) (c : Int) (n i : Nat) := pickAt c n f.spec.steps i

def File.typed (f : File) (xs : List Int) (c : Int) := Term.ret (applySteps xs c f.edit.steps)

def File.output (f : File) (xs : List Int) (c : Int) := f.edit.output xs c

def File.post (f : File) (xs : List Int) (c : Int) (ys : List Int) :=
  Indexed.Formula.input.post c (applySteps xs c f.spec.steps) ys

def File.checked (f : File) (xs : List Int) (c : Int) (ys : List Int) : Option Bool :=
  (f.spec.output xs c).bind fun expected => (Indexed.Formula.input.check c expected ys).toOption

def File.judge (f : File) (xs : List Int) (c : Int) :=
  (f.output xs c).any fun ys => f.checked xs c ys == some true

def File.test (f : File) (xs : List Int) (c : Int) (ys : List Int) :=
  let expected := applySteps xs c f.spec.steps
  ys.length == expected.length && Indexed.Formula.input.all c expected ys

variable {xs ys : List Int}

theorem legal_steps (steps : List Step) (c : Int) (valid : xs.length < NativeArray.limit) :
    (applySteps xs c steps).length < NativeArray.limit := by rw [length_steps]; exact valid

theorem File.returns (f : File) (c : Int) (valid : xs.length < NativeArray.limit) :
    f.output xs c = some (applySteps xs c f.edit.steps) := f.edit.executes xs valid c

theorem File.checks (f : File) (c : Int)
    (valid : xs.length < NativeArray.limit) (legal : ys.length < NativeArray.limit) :
    f.checked xs c ys = some (f.test xs c ys) ∧
    (f.post xs c ys).execute = .ok (f.test xs c ys) := by
  have small := legal_steps f.spec.steps c valid
  constructor
  · rw [checked, f.spec.executes xs valid, Option.bind_some, Indexed.Formula.checks _ _ small legal]
    rfl
  · exact Indexed.Formula.post_executes _ _ small

theorem File.test_iff (f : File) (c : Int) :
    f.test xs c ys = true ↔ ys = applySteps xs c f.spec.steps := by
  have eq : ((applySteps xs c f.spec.steps).mapIdx (fun j x => Indexed.Formula.input.value c j x)) =
      applySteps xs c f.spec.steps := by
    apply List.ext_getElem List.length_mapIdx
    intro i hi _
    rw [List.getElem_mapIdx]
    rfl
  exact (Indexed.Formula.all_iff .input c).trans (by rw [eq])

theorem File.judge_iff (f : File) (xs : List Int) (c : Int) :
    f.judge xs c = true ↔ ∃ ys, f.output xs c = some ys ∧ f.checked xs c ys = some true := by
  simp [judge, Option.any_eq_true]

theorem File.correct_iff (f : File) (c : Int) (valid : xs.length < NativeArray.limit) :
    f.judge xs c = true ↔ applySteps xs c f.edit.steps = applySteps xs c f.spec.steps := by
  rw [judge_iff, f.returns c valid]
  simp only [Option.some.injEq, exists_eq_left', (f.checks c valid (legal_steps f.edit.steps c valid)).1,
    f.test_iff]

theorem File.characterize (f : File) :
    (∀ xs : List Int, xs.length < NativeArray.limit → ∀ c, f.judge xs c = true) ↔
    ∀ (c : Int) (n i : Nat), n < NativeArray.limit → i < n →
      f.pick c n i = f.expect c n i := by
  unfold pick expect
  rw [← symbolic_iff]
  exact forall_congr' fun _ => forall_congr' fun valid =>
    forall_congr' fun c => f.correct_iff c valid

end ECMA.Arrays.Sparse.RangeOps
