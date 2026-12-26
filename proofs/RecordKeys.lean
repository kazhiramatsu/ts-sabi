import RecordFields
import RecordTypes

/- A union exposes only keys guaranteed by every variant. Indexed
   access collects the alternatives for every key in the index type. -/
namespace Source.Scalar.Schema
open Primitive Structural

def keys (s : Schema) : Option Labels :=
  Labels.canonical ((s.rows.flatMap (fun r => r.map Prod.fst)).filter (allPresent s.rows))

theorem keys_iff {s : Schema} {d : Labels} (nd : s.distinct = true)
    (ok : s.keys = some d) (k : Key) :
    k ∈ d.values ↔ ∀ v : s.Payload, s.Valid v → ∃ x, s.object v k = some x := by
  rw [Labels.canonical_mem ok, List.mem_filter, all_present_iff nd (by exact fun _ h => h)]
  constructor
  · exact fun h v valid => h.2 v valid (s.view_keys v).1
  · intro all
    refine ⟨?_, fun v valid _ => all v valid⟩
    obtain ⟨f, present⟩ := (property_iff nd k).mp (all s.sample s.sample_valid)
    exact List.mem_flatMap.mpr ⟨_, (s.view_keys s.sample).1,
      List.mem_map.mpr ⟨(k,f),lookup_mem present,rfl⟩⟩

def selections (s : Schema) (d : Labels) : List Field :=
  d.values.flatMap fun k => s.rows.filterMap fun row => row.lookup k

theorem selections_iff (s : Schema) (d : Labels) (f : Field) :
    f ∈ s.selections d ↔ ∃ k ∈ d.values, ∃ row ∈ s.rows, row.lookup k = some f := by
  simp only [selections, List.mem_flatMap, List.mem_filterMap]

def indexedDomain (s : Schema) (d : Labels) : Option Domain :=
  Domain.select fun a => (s.selections d).any fun f => f.tag == a

theorem indexedDomain_iff {s : Schema} {d : Labels} {tags : Domain}
    (nd : s.distinct = true) (ok : s.indexedDomain d = some tags) (a : Atom) :
    a ∈ tags.tags ↔ ∃ k ∈ d.values, s.Reaches s.rows k a := by
  rw [Domain.select_iff ok, List.any_eq_true]
  constructor
  · rintro ⟨f,h,tag⟩
    obtain ⟨k,mem,row,active,present⟩ := (s.selections_iff d f).mp h
    obtain ⟨v,valid,rfl⟩ := s.inhabit_row _ active
    obtain ⟨x,seen,accept⟩ := (s.active_models v nd).2 k f (lookup_mem present)
    exact ⟨k,mem,v,valid,active,x,seen,(field_tag accept).trans (beq_iff_eq.mp tag)⟩
  · rintro ⟨k,mem,v,_,active,x,seen,rfl⟩
    obtain ⟨f,present,tag⟩ := property_tag nd seen
    exact ⟨f,(s.selections_iff d f).mpr ⟨k,mem,_,active,present⟩,beq_iff_eq.mpr tag⟩

def indexedLabels (s : Schema) (d : Labels) : Option Labels :=
  Labels.canonical ((s.selections d).filterMap fun f => match f with
    | .label x => some x.val
    | _ => none)

theorem indexedLabels_iff {s : Schema} {d labels : Labels}
    (ok : s.indexedLabels d = some labels) (x : Key) :
    x ∈ labels.values ↔ ∃ l, Field.label l ∈ s.selections d ∧ l.val = x := by
  rw [Labels.canonical_mem ok, List.mem_filterMap]
  constructor
  · rintro ⟨f,mem,eq⟩
    cases f <;> try cases eq
    exact ⟨_,mem,rfl⟩
  · rintro ⟨l,mem,rfl⟩
    exact ⟨.label l,mem,rfl⟩

end Source.Scalar.Schema
