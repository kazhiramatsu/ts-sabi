import EcmaArrayRangeSymbolic

namespace ECMA.Arrays.Sparse.RangeOps
open Primitive Splice

-- The list semantics executes left-to-right, materializing the array
-- after each operation. The symbolic specification follows only the
-- selected index in the opposite direction.
def Step.apply (m : Step) (xs : List Int) (c : Int) :=
  xs.mapIdx fun i _ => (m.pick c xs.length i).lookup xs

def applySteps (xs : List Int) (c : Int) (steps : List Step) :=
  steps.foldl (fun current m => m.apply current c) xs

def execute (xs : List Int) (c : Int) (steps : List Step) : Option (List Int) := do
  let methods ← steps.mapM (Step.runtime c)
  let out := chain (copy xs) methods
  if out.error.isSome then none else Dense.values out.active

variable {xs : List Int} {i : Nat}

theorem Step.length (m : Step) (xs : List Int) (c : Int) :
    (m.apply xs c).length = xs.length := List.length_mapIdx

theorem length_steps (xs : List Int) (c : Int) (steps : List Step) :
    (applySteps xs c steps).length = xs.length := by
  induction steps generalizing xs with
  | nil => rfl
  | cons m rest ih => exact (ih _).trans (m.length xs c)

theorem lookup_step (m : Step) (c : Int) (v : Pick) (bound : v.inside xs.length) :
    v.lookup (m.apply xs c) = (v.compose (fun j => m.pick c xs.length j)).lookup xs := by
  cases v with
  | constant => rfl
  | source i =>
    have h : i < xs.length := bound
    rw [Pick.lookup, List.getElem?_eq_getElem (by rw [m.length]; exact h)]
    simp only [Option.getD_some, Step.apply, List.getElem_mapIdx, Pick.compose]

theorem index_steps (c : Int) (steps : List Step) (inside : i < xs.length) :
    (applySteps xs c steps)[i]? = some ((pickAt c xs.length steps i).lookup xs) := by
  induction steps generalizing xs with
  | nil =>
    change xs[i]? = some (xs[i]?.getD 0)
    rw [List.getElem?_eq_getElem inside]
    rfl
  | cons m rest ih =>
    change (applySteps (m.apply xs c) c rest)[i]? = _
    rw [ih (by rw [m.length]; exact inside), m.length,
      lookup_step m c _ (pick_inside rest c inside)]
    rfl

private theorem read_all (s t : State) (indices : List Nat)
    (same : ∀ i ∈ indices, present s i = present t i) :
    indices.mapM (Dense.read s) = indices.mapM (Dense.read t) := by
  induction indices with
  | nil => rfl
  | cons j rest ih =>
    have eq : s.get (.nat j) = t.get (.nat j) :=
      congrArg (fun v => v.getD .undef) (same j List.mem_cons_self)
    have one : Dense.read s j = Dense.read t j := by rw [Dense.read, Dense.read, eq]
    rw [List.mapM_cons, List.mapM_cons, one, ih (fun i mem => same i (List.mem_cons_of_mem _ mem))]

theorem values_of (s : State) (length : s.length = xs.length)
    (reads : ∀ i, i < xs.length → present s i = xs[i]?.map Value.big) :
    Dense.values s = some xs := by
  rw [← Dense.values_copy xs, Dense.values, Dense.values, Dense.copy_length, length]
  apply read_all
  intro i h
  rw [present_copy, reads i (List.mem_range.mp h)]

theorem complete (c : Int) (steps : List Step) (valid : xs.length < NativeArray.limit) :
    execute xs c steps = some (applySteps xs c steps) := by
  obtain ⟨success,_,h⟩ := effect (copy_ordinary valid) (steps.map (Step.method c))
  rw [Dense.copy_length] at h
  simp only [execute, runtime_methods, bind, Option.bind, success, Option.isSome_none,
    Bool.false_eq_true, ite_false]
  apply values_of
  · rw [length_steps, h.length, Dense.copy_length]
  · intro j inside
    rw [length_steps] at inside
    rw [h.read _ (by rw [Dense.copy_length]; exact inside), index_steps c steps inside,
      (selected steps c xs.length j).read (pick_inside steps c inside)]
    rfl

end ECMA.Arrays.Sparse.RangeOps
