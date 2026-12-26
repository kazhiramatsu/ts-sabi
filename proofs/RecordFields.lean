import RecordProjection
import ScalarDomain

/- A property is typed by all the variants in which it is present.
   This preserves correlations between a literal discriminant and the
   runtime tag of a second, non-literal field. -/
namespace Structural
open Primitive

def Field.tag : Field → Atom
  | .text | .label _ => .str
  | .number => .num
  | .big => .big
  | .boolean | .flag _ => .bool

theorem field_tag {f : Field} {v : Value} (h : Accepts f v) : v.tag = f.tag := by
  cases f <;> cases v <;> simp_all [Accepts, Field.tag]

end Structural

namespace Source.Scalar
open Primitive Structural

def fieldDomain (rows : List Shape) (k : Key) : Option Domain :=
  Domain.select fun a => rows.any fun r => (r.lookup k).any fun f => f.tag == a

theorem field_domain_iff {rows : List Shape} {k : Key} {d : Domain}
    (ok : fieldDomain rows k = some d) (a : Atom) :
    a ∈ d.tags ↔ ∃ r ∈ rows, ∃ f, r.lookup k = some f ∧ f.tag = a := by
  rw [Domain.select_iff ok, List.any_eq_true]
  simp only [Option.any_eq_true, beq_iff_eq]

namespace Schema

theorem inhabit_row (s : Schema) (r : Shape) (member : r ∈ s.rows) :
    ∃ v : s.Payload, s.Valid v ∧ s.active v = r := by
  induction s with
  | last row =>
    obtain rfl := List.mem_singleton.mp member
    exact ⟨_, sample_valid _, rfl⟩
  | more row rest ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨_, sample_valid _, rfl⟩
    · obtain ⟨v, h, eq⟩ := ih tail
      exact ⟨Sum.inr v, h, eq⟩

theorem property_iff {s : Schema} {v : s.Payload} (nd : s.distinct = true) (k : Key) :
    (∃ x, s.object v k = some x) ↔ ∃ f, (s.active v).lookup k = some f := by
  have keys := (s.view_keys v).2
  constructor
  · rintro ⟨x, present⟩
    have seen : k ∈ (s.view v).map Prod.fst := by
      unfold object at present
      obtain ⟨a, b, eq, _⟩ := List.lookup_eq_some_iff.mp present
      rw [eq]
      simp
    rw [keys] at seen
    obtain ⟨⟨_, f⟩, mem, rfl⟩ := List.mem_map.mp seen
    simp only [distinct, List.all_eq_true, decide_eq_true_eq] at nd
    exact ⟨f, lookup_of_mem (nd _ (s.view_keys v).1) mem⟩
  · rintro ⟨f, found⟩
    obtain ⟨x, read, _⟩ := (s.active_models v nd).2 k f (lookup_mem found)
    exact ⟨x, read⟩

theorem property_tag {s : Schema} {v : s.Payload} {k : Key} {x : Value}
    (nd : s.distinct = true) (present : s.object v k = some x) :
    ∃ f, (s.active v).lookup k = some f ∧ f.tag = x.tag := by
  obtain ⟨f, found⟩ := (property_iff nd k).mp ⟨x, present⟩
  obtain ⟨y, read, ok⟩ := (s.active_models v nd).2 k f (lookup_mem found)
  rw [present] at read
  cases read
  exact ⟨_, found, (field_tag ok).symm⟩

def Reaches (s : Schema) (rows : List Shape) (k : Key) (a : Atom) : Prop :=
  ∃ v : s.Payload, s.Valid v ∧ s.active v ∈ rows ∧
    ∃ x, s.object v k = some x ∧ x.tag = a

theorem reaches_iff {s : Schema} {rows : List Shape} {k : Key} {d : Domain}
    (nd : s.distinct = true) (subset : rows ⊆ s.rows)
    (ok : fieldDomain rows k = some d) (a : Atom) :
    a ∈ d.tags ↔ s.Reaches rows k a := by
  rw [field_domain_iff ok]
  constructor
  · rintro ⟨r, mem, f, read, rfl⟩
    obtain ⟨v, valid, active⟩ := s.inhabit_row r (subset mem)
    subst r
    obtain ⟨x, present, h⟩ := (s.active_models v nd).2 k f (lookup_mem read)
    exact ⟨v, valid, mem, x, present, field_tag h⟩
  · rintro ⟨v, _, mem, x, present, rfl⟩
    exact ⟨_, mem, property_tag nd present⟩

theorem narrowed_field {s : Schema} {rows : List Shape} {k : Key} {d : Domain}
    {t : Test} {b : Bool} (nd : s.distinct = true)
    (branch : t.select b s.rows = some rows) (ok : fieldDomain rows k = some d) (a : Atom) :
    a ∈ d.tags ↔ ∃ v : s.Payload, s.Valid v ∧ Test.eval (actual (s.object v)) t = some b ∧
      ∃ x, s.object v k = some x ∧ x.tag = a := by
  rw [reaches_iff nd (Test.select_sublist branch).subset ok]
  simp only [Reaches, s.active_narrowed _ nd branch]

def allPresent (rows : List Shape) (k : Key) : Bool :=
  rows.all fun r => (r.lookup k).isSome

theorem all_present_iff {s : Schema} {rows : List Shape} (nd : s.distinct = true)
    (subset : rows ⊆ s.rows) (k : Key) :
    allPresent rows k = true ↔
      ∀ v : s.Payload, s.Valid v → s.active v ∈ rows → ∃ x, s.object v k = some x := by
  simp only [allPresent, List.all_eq_true, Option.isSome_iff_exists]
  constructor
  · exact fun h v _ mem => (property_iff nd k).mpr (h _ mem)
  · intro h r mem
    obtain ⟨v, valid, active⟩ := s.inhabit_row r (subset mem)
    subst r
    exact (property_iff nd k).mp (h _ valid mem)

end Schema
end Source.Scalar
