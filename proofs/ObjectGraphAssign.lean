import ObjectGraphCore
import ObjectKeyOrder

/- Object.assign copies one source at a time, in ordinary own-key
   order. Snapshots include array length but the non-enumerable slot
   is skipped. Copied references keep their original identity. -/
namespace ECMA.Objects.Graph
open Script (Linear number)

def Layout (s t : Store) := ∀ r, (t r).size = (s r).size ∧ (t r).proto = (s r).proto ∧
  (t r).fields.map Prod.fst = (s r).fields.map Prod.fst

theorem Layout.refl (s : Store) : Layout s s := fun _ => ⟨rfl, rfl, rfl⟩

theorem Layout.trans {a b c : Store} (h : Layout a b) (j : Layout b c) : Layout a c := by
  intro r
  exact ⟨(j r).1.trans (h r).1, (j r).2.1.trans (h r).2.1, (j r).2.2.trans (h r).2.2⟩

def keys (s : Store) (src : Ref) := KeyOrder.own (heap s 0 src)

theorem same_keys (s : Store) (src : Ref) (x : Int) : (heap s x src).ownKeys = keys s src := by
  simp [heap, keys, KeyOrder.own_eq, Obj.ownKeys, Cell.obj, properties, List.map_map, Function.comp_def]

theorem Layout.keys_eq {s t : Store} (layout : Layout s t) (src : Ref) (x y : Int) :
    (heap t y src).ownKeys = (heap s x src).ownKeys := by
  have fields := (layout src).2.2
  simp [heap, Obj.ownKeys, Cell.obj, properties, List.map_map, Function.comp_def,
    (layout src).1, fields]

def copy (s : Store) (dst src : Ref) (k : Key) : Option Delta := do
  let d ← match (s src).fields.lookup k with
    | none => some (Delta.keep s)
    | some v => write s dst k v
  return d.prepend (.inspect src k)

def copyList (dst src : Ref) (s : Store) : List Key → Option Delta
  | [] => some (Delta.keep s)
  | k :: ks => do
    let first ← copy s dst src k
    let rest ← copyList dst src first.store ks
    return first.thenDo rest

def source (s : Store) (dst src : Ref) : Option Delta := do
  let d ← copyList dst src s (keys s src)
  return d.prepend (.keys src (keys s src))

def assign (dst : Ref) (s : Store) : List Ref → Option Delta
  | [] => some (Delta.keep s)
  | src :: tail => do
    let step ← source s dst src
    let rest ← assign dst step.store tail
    return step.thenDo rest

abbrev dispatch := ordinary Locals.noHooks 1

variable {s : Store} {dst src : Ref} {k : Key} {d : Delta}

theorem copy_exact (ran : copy s dst src k = some d) :
    Layout s d.store ∧ ∀ x, copyKey dispatch dst src k (heap s x) = some (d.out x ()) := by
  unfold copy at ran
  cases h : (s src).fields.lookup k with
  | none =>
    rw [h] at ran
    cases ran
    exact ⟨Layout.refl _, fun x => copy_ignored Locals.noHooks 1 dst (hidden x h)⟩
  | some v =>
    rw [h] at ran
    obtain ⟨step, wrote, eq⟩ := Option.bind_eq_some_iff.mp ran
    cases eq
    exact ⟨write_layout (d := step) wrote, fun x =>
      copy_after_get (found x h) rfl (get_value x h) (set_value x wrote)⟩

theorem copy_list_exact {ks : List Key} (ran : copyList dst src s ks = some d) :
    Layout s d.store ∧ ∀ x, copyKeys dispatch dst src ks (heap s x) = some (d.out x ()) := by
  induction ks generalizing s d with
  | nil =>
    cases ran
    exact ⟨Layout.refl _, fun _ => rfl⟩
  | cons k ks ih =>
    obtain ⟨first, h, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨last, j, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨a, one⟩ := copy_exact h
    obtain ⟨b, all⟩ := ih j
    exact ⟨a.trans b, fun x => bind_ok (one x) (all x)⟩

theorem source_exact (ran : source s dst src = some d) :
    Layout s d.store ∧ ∀ x, assignOne dispatch dst (.ref src) (heap s x) =
      some (d.out x ()) := by
  obtain ⟨step, h, eq⟩ := Option.bind_eq_some_iff.mp ran
  cases eq
  obtain ⟨a, all⟩ := copy_list_exact h
  refine ⟨a, fun x => ?_⟩
  simp only [Delta.prepend, Delta.out]
  rw [← same_keys s src x]
  apply assign_snapshot
  rw [same_keys]
  exact all x

theorem assign_exact {sources : List Ref} (ran : assign dst s sources = some d) :
    Layout s d.store ∧ ∀ x, objectAssign dispatch dst (sources.map Val.ref) (heap s x) =
      some (d.out x (.ref dst)) := by
  induction sources generalizing s d with
  | nil =>
    cases ran
    exact ⟨Layout.refl _, fun _ => rfl⟩
  | cons src sources ih =>
    obtain ⟨first, h, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨last, j, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨a, one⟩ := source_exact h
    obtain ⟨b, all⟩ := ih j
    exact ⟨a.trans b, fun x => bind_ok (one x) (all x)⟩

end ECMA.Objects.Graph
