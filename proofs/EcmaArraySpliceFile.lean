import EcmaArraySplicePatch

namespace ECMA.Arrays.Sparse.Splice

structure File where
  name : Ident
  array : Ident
  capture : Option Ident
  target : Option Ident
  edit : Patch
  postArray : Ident
  postCapture : Option Ident
  result : Ident
  expected : Ident
  spec : Patch
  item : Ident
  index : Ident
  deriving DecidableEq

def File.typed (f : File) (xs : List Int) (c : Int) := f.edit.typed xs c

def File.output (f : File) (xs : List Int) (c : Int) :=
  (f.edit.runtime xs c f.target.isSome).bind Dense.values

def File.post (f : File) (xs : List Int) (c : Int) (ys : List Int) :=
  Term.bind (f.spec.typed xs c) fun expected => Indexed.Formula.input.post c expected ys

def File.checked (f : File) (xs : List Int) (c : Int) (ys : List Int) : Option Bool :=
  (f.spec.expected xs c).bind fun expected => (Indexed.Formula.input.check c expected ys).toOption

def File.judge (f : File) (xs : List Int) (c : Int) :=
  (f.output xs c).any fun ys => f.checked xs c ys == some true

def File.test (f : File) (xs : List Int) (c : Int) (ys : List Int) :=
  let expected := f.spec.apply xs c
  ys.length == expected.length && Indexed.Formula.input.all c expected ys

variable {xs ys : List Int}

theorem File.returns (f : File) (c : Int) (valid : xs.length < NativeArray.limit) :
    f.output xs c = some (f.edit.apply xs c) := by
  rw [output, Patch.executes _ valid, Option.bind_some, Dense.values_copy]

theorem File.checks (f : File) (c : Int)
    (valid : xs.length < NativeArray.limit) (legal : ys.length < NativeArray.limit) :
    f.checked xs c ys = some (f.test xs c ys) ∧
    (f.post xs c ys).execute = .ok (f.test xs c ys) := by
  have small := f.spec.valid valid c
  constructor
  · rw [checked, f.spec.expected_eq valid, Option.bind_some, Indexed.Formula.checks _ _ small legal]
    rfl
  · rw [post, Term.execute_bind, Patch.typed_executes]
    exact Indexed.Formula.post_executes _ _ small

theorem File.test_iff (f : File) (c : Int) :
    f.test xs c ys = true ↔ ys = f.spec.apply xs c := by
  have eq : ((f.spec.apply xs c).mapIdx (fun j x => Indexed.Formula.input.value c j x)) =
      f.spec.apply xs c := by
    apply List.ext_getElem List.length_mapIdx
    intro i hi _
    rw [List.getElem_mapIdx]
    rfl
  exact (Indexed.Formula.all_iff .input c).trans (by rw [eq])

theorem File.judge_iff (f : File) (xs : List Int) (c : Int) :
    f.judge xs c = true ↔ ∃ ys, f.output xs c = some ys ∧ f.checked xs c ys = some true := by
  simp [judge, Option.any_eq_true]

theorem File.correct_iff (f : File) (c : Int) (valid : xs.length < NativeArray.limit) :
    f.judge xs c = true ↔ f.edit.apply xs c = f.spec.apply xs c := by
  rw [judge_iff, f.returns c valid]
  simp only [Option.some.injEq, exists_eq_left', (f.checks c valid (f.edit.valid valid c)).1,
    f.test_iff]

theorem File.characterize (f : File) :
    (∀ xs : List Int, xs.length < NativeArray.limit → ∀ c, f.judge xs c = true) ↔
      f.edit.remove = f.spec.remove ∧ (f.edit.start = f.spec.start ∨ f.edit.remove = 0) ∧
      ∀ c, f.edit.values c = f.spec.values c := by
  rw [← patches_iff]
  exact forall_congr' fun _ => forall_congr' fun valid =>
    forall_congr' fun c => f.correct_iff c valid

end ECMA.Arrays.Sparse.Splice
