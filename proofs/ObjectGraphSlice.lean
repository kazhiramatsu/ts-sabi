import ObjectGraphAssign

/- Array rest over dense, unmodified intrinsic iterators. The positions
   consumed by bindings and elisions both count. The new array always
   starts at index zero, even if its first source index is nonzero. -/
namespace ECMA.Objects.Graph
open Script (Linear number)

def materialize (x : Int) (rows : Fields Linear) : List (Key × Val) :=
  rows.map fun (k, p) => (k, p.eval (number x))

def elements (s : Store) (src : Ref) : List Nat → Option (Fields Linear)
  | [] => some []
  | i :: rest => do
    let v ← (s src).fields.lookup (Key.index i)
    return (.index i, v) :: (← elements s src rest)

def reindex (values : List (Key × α)) : List (Key × α) :=
  values.zipIdx.map fun (entry, i) => (Key.index i, entry.2)

theorem reindex_at {values : List (Key × α)} {i : Nat} {k : Key} {v : α}
    (found : values[i]? = some (k,v)) : (reindex values)[i]? = some (Key.index i, v) := by
  simp [reindex, List.getElem?_map, List.getElem?_zipIdx, found]

theorem reindex_keys (values : List (Key × α)) :
    (reindex values).map Prod.fst = (List.range values.length).map Key.index := by
  apply List.ext_getElem (by simp [reindex])
  intro i left right
  simp [reindex]

@[simp] theorem reindex_length (values : List (Key × α)) : (reindex values).length = values.length := by
  simp [reindex]

theorem materialize_reindex (x : Int) (rows : Fields Linear) :
    materialize x (reindex rows) = reindex (materialize x rows) := by
  simp [materialize, reindex, List.zipIdx_map, List.map_map, Function.comp_def]

variable {s : Store} {src : Ref} {indices : List Nat} {rows : Fields Linear}

theorem elements_length (ran : elements s src indices = some rows) : rows.length = indices.length := by
  induction indices generalizing rows with
  | nil => cases ran; rfl
  | cons i rest ih =>
    obtain ⟨v, _, tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨vs, ok, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    exact congrArg Nat.succ (ih ok)

theorem elements_at {i j : Nat} {v : Point Linear}
    (ran : elements s src indices = some rows) (index : indices[i]? = some j)
    (found : (s src).fields.lookup (.index j) = some v) :
    rows[i]? = some (.index j, v) := by
  induction indices generalizing rows i with
  | nil => contradiction
  | cons m rest ih =>
    obtain ⟨p, head, tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨ps, ok, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    cases i with
    | zero =>
      cases index
      obtain rfl := Option.some.inj (found.symm.trans head)
      rfl
    | succ i => exact ih (rows := ps) (i := i) ok index

def suffixRows (s : Store) (src : Ref) (n skip : Nat) : Option (Fields Linear) := do
  if (s src).size = some n ∧ ((s src).fields.lookup Dense.lengthKey).isNone then
    let rows ← elements s src ((List.range n).drop skip)
    return reindex rows
  else none

theorem suffix_size {n skip : Nat} (ran : suffixRows s src n skip = some rows) :
    rows.length = n - skip ∧ rows.map Prod.fst = (List.range (n - skip)).map Key.index := by
  unfold suffixRows at ran
  split at ran
  · obtain ⟨values, found, eq⟩ := Option.bind_eq_some_iff.mp ran
    cases eq
    simp [reindex_keys, elements_length found]
  · contradiction

theorem suffix_at {n skip i : Nat} {v : Point Linear}
    (ran : suffixRows s src n skip = some rows) (inside : skip + i < n)
    (hit : (s src).fields.lookup (.index (skip + i)) = some v) :
    rows[i]? = some (.index i, v) := by
  unfold suffixRows at ran
  split at ran
  · obtain ⟨values, found, eq⟩ := Option.bind_eq_some_iff.mp ran
    cases eq
    exact reindex_at (elements_at found (by rw [List.getElem?_drop, List.getElem?_range inside]) hit)
  · contradiction

end ECMA.Objects.Graph
