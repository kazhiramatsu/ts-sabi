import RecordMeet
import ScalarLabels

/- Distribute intersection over a finite union of records. A pair of
   incompatible alternatives contributes no rows. The order of keys in
   the surviving products does not affect which objects they model. -/
namespace Structural.Meet

-- Identifiers are ordered by Unicode scalar in the source reader. UTF-16
-- surrogate pairs sort after all single code units in that order.
def keyRank (k : Key) : List Nat :=
  k.map fun c =>
    let u := c.toNat
    if 55296 ≤ u && u < 57344 then u + 65536 else u

def canonical (r : Shape) : Shape :=
  Source.Scalar.sortBy (fun a b => decide (keyRank a.1 ≤ keyRank b.1)) r

theorem canonical_perm (r : Shape) : (canonical r).Perm r :=
  Source.Scalar.sortBy_perm _ _

theorem canonical_models (r : Shape) (o : Object) :
    Models (canonical r) o ↔ Models r o := by
  simp only [Models, (canonical_perm r).mem_iff]

def intersect (xs ys : List Shape) : List Shape :=
  xs.flatMap fun s => ys.filterMap fun t => (rows s t).map canonical

theorem mem_intersect {r : Shape} {xs ys : List Shape} :
    r ∈ intersect xs ys ↔ ∃ s ∈ xs, ∃ t ∈ ys, ∃ raw,
      rows s t = some raw ∧ canonical raw = r := by
  simp only [intersect, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff]

theorem intersect_iff (xs ys : List Shape) (o : Object) :
    InUnion (intersect xs ys) o ↔ InUnion xs o ∧ InUnion ys o := by
  constructor
  · rintro ⟨r, mem, h⟩
    obtain ⟨s, ms, t, mt, raw, ok, rfl⟩ := mem_intersect.mp mem
    obtain ⟨l, r⟩ := (rows_iff _ _ o).mp ⟨_, ok, (canonical_models _ _).mp h⟩
    exact ⟨⟨_, ms, l⟩, ⟨_, mt, r⟩⟩
  · rintro ⟨⟨s, ms, l⟩, ⟨t, mt, r⟩⟩
    obtain ⟨raw, ok, h⟩ := (rows_iff s t o).mpr ⟨l, r⟩
    exact ⟨_, mem_intersect.mpr ⟨s, ms, t, mt, raw, ok, rfl⟩, (canonical_models _ _).mpr h⟩

theorem intersect_distinct {xs ys : List Shape} (nd : ∀ r ∈ ys, (r.map Prod.fst).Nodup)
    (r : Shape) (mem : r ∈ intersect xs ys) : (r.map Prod.fst).Nodup := by
  obtain ⟨_, _, t, mt, raw, ok, rfl⟩ := mem_intersect.mp mem
  exact ((canonical_perm raw).map Prod.fst).nodup_iff.mpr (rows_distinct ok (nd _ mt))

theorem intersect_empty {xs ys : List Shape} (nd : ∀ r ∈ ys, (r.map Prod.fst).Nodup) :
    intersect xs ys = [] ↔ ∀ o, InUnion xs o → InUnion ys o → False := by
  constructor
  · intro empty o x y
    obtain ⟨_, mem, _⟩ := (intersect_iff xs ys o).mpr ⟨x, y⟩
    rw [empty] at mem
    contradiction
  · intro disjoint
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r mem
    have model := test_models r (intersect_distinct nd r mem) .boolean
    obtain ⟨left, right⟩ := (intersect_iff _ _ _).mp ⟨r, mem, model⟩
    exact disjoint _ left right

theorem greatest_lower_bound (xs ys zs : List Shape) :
    (∀ o, InUnion zs o → InUnion (intersect xs ys) o) ↔
      (∀ o, InUnion zs o → InUnion xs o) ∧ (∀ o, InUnion zs o → InUnion ys o) := by
  simp only [intersect_iff]
  exact ⟨fun h => ⟨fun o ho => (h o ho).1, fun o ho => (h o ho).2⟩,
    fun ⟨l, r⟩ o h => ⟨l o h, r o h⟩⟩

end Structural.Meet
