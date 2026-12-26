import RecordRows
import RecordUnion

/- A schema is a nonempty sum of products. Its inhabitants quantify over
   every variant and every field. A projection is permitted only when
   each source value belongs to at least one target row. -/
namespace Source.Scalar
open Structural Primitive

inductive Schema where
  | last (row : Shape)
  | more (row : Shape) (rest : Schema)
  deriving DecidableEq

namespace Schema

def rows : Schema → List Shape
  | .last r => [r]
  | .more r tail => r :: tail.rows

def ofRows : List Shape → Option Schema
  | [] => none
  | [r] => some (.last r)
  | r :: s :: tail => (ofRows (s :: tail)).map (.more r)

theorem ofRows_rows (s : Schema) : ofRows s.rows = some s := by
  induction s with
  | last => rfl
  | more r t ih =>
    rw [rows]
    have nonempty : t.rows ≠ [] := by cases t <;> simp [rows]
    cases eq : t.rows with
    | nil => contradiction
    | cons => rw [ofRows, ← eq, ih]; rfl

def Payload : Schema → Type
  | .last row => Row.Payload row
  | .more row tail => Sum (Row.Payload row) tail.Payload

def sample : (s : Schema) → s.Payload
  | .last r => Row.sample r
  | .more r _ => .inl (Row.sample r)

instance (s : Schema) : Inhabited s.Payload := ⟨s.sample⟩

def inspect : (s : Schema) → s.Payload → Shape × View
  | .last r, v => (r, Row.view r v)
  | .more r _, .inl v => (r, Row.view r v)
  | .more _ tail, .inr v => tail.inspect v

def active (s : Schema) (v : s.Payload) := (s.inspect v).1
def view (s : Schema) (v : s.Payload) := (s.inspect v).2
def object (s : Schema) (v : s.Payload) : Object := fun k => (s.view v).lookup k

def Valid (s : Schema) (v : s.Payload) : Prop := ∀ p ∈ s.view v, p.2.Valid

instance (s : Schema) (v : s.Payload) : Decidable (s.Valid v) := by
  unfold Valid
  infer_instance

theorem sample_valid (s : Schema) : s.Valid s.sample := by
  cases s <;> exact Row.sample_valid _

def distinct (s : Schema) : Bool := s.rows.all fun r => decide (r.map Prod.fst).Nodup

def accepts (s t : Schema) : Bool :=
  s.distinct && s.rows.all fun r => Union.fits r t.rows

theorem accepts_iff (s t : Schema) :
    s.accepts t = true ↔ s.distinct = true ∧
      ∀ o, InUnion s.rows o → InUnion t.rows o := by
  rw [accepts, Bool.and_eq_true, List.all_eq_true]
  refine and_congr_right fun distinct => ?_
  simp only [Schema.distinct, List.all_eq_true, decide_eq_true_eq] at distinct
  constructor
  · rintro fit o ⟨r, hr, model⟩
    exact (Union.fits_iff r t.rows (distinct r hr)).mp (fit r hr) o model
  · intro includeAll r hr
    exact (Union.fits_iff r t.rows (distinct r hr)).mpr fun o model =>
      includeAll o ⟨r, hr, model⟩

theorem accepts_trans {s t u : Schema} (st : s.accepts t = true) (tu : t.accepts u = true) :
    s.accepts u = true := by
  obtain ⟨nd, one⟩ := (s.accepts_iff t).mp st
  have two := ((t.accepts_iff u).mp tu).2
  exact (s.accepts_iff u).mpr ⟨nd, fun o h => two o (one o h)⟩

def construct : (s : Schema) → Nat → Object → Option s.Payload
  | .last r, 0, o => Row.assemble r o
  | .last _, _+1, _ => none
  | .more r _, 0, o => (Row.assemble r o).map Sum.inl
  | .more _ tail, k+1, o => (tail.construct k o).map Sum.inr

def convert (r : Shape) (o : Object) : (t : Schema) → Option t.Payload
  | .last target =>
    if compatible r target then Row.assemble target o else none
  | .more target tail =>
    if compatible r target then (Row.assemble target o).map Sum.inl
    else (convert r o tail).map Sum.inr

theorem inspect_row (s : Schema) (x : s.Payload) :
    ∃ r ∈ s.rows, ∃ v, s.inspect x = (r, Row.view r v) := by
  induction s with
  | last r => exact ⟨r, List.mem_cons_self, x, rfl⟩
  | more r tail ih =>
    change Sum _ _ at x
    cases x with
    | inl v => exact ⟨r, List.mem_cons_self, v, rfl⟩
    | inr v =>
      obtain ⟨_, h, _, eq⟩ := ih v
      exact ⟨_, List.mem_cons_of_mem _ h, _, eq⟩

theorem convert_visible (r : Shape) (o : Object) (t : Schema)
    (nd : (r.map Prod.fst).Nodup) (model : Models r o)
    (ok : t.rows.any (compatible r) = true) :
    ∃ v, convert r o t = some v ∧ Row.visible o (t.view v) := by
  induction t with
  | last target =>
    simp [rows] at ok
    obtain ⟨v,made,visible⟩ := Row.realize target o ((compatible_iff _ _ nd).mp ok _ model)
    exact ⟨v, by rw [convert, ok]; exact made, visible⟩
  | more target tail ih =>
    by_cases matched : compatible r target = true
    · obtain ⟨v,made,visible⟩ := Row.realize target o ((compatible_iff _ _ nd).mp matched _ model)
      refine ⟨Sum.inl v, ?_, visible⟩
      rw [convert, ite_eq_left matched, made]; rfl
    · obtain ⟨v,made,visible⟩ := ih (by simpa [rows, matched] using ok)
      refine ⟨Sum.inr v, ?_, visible⟩
      rw [convert, ite_eq_right matched, made]; rfl

def projection (s t : Schema) (v : s.Payload) :=
  convert (Union.matched (s.active v) (s.object v) t.rows) (s.object v) t

theorem projection_total (s t : Schema) (ok : s.accepts t = true) (v : s.Payload) :
    ∃ x, s.projection t v = some x ∧ Row.visible (s.object v) (t.view x) := by
  obtain ⟨r, member, p, eq⟩ := s.inspect_row v
  unfold accepts distinct at ok
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at ok
  have nd := of_decide_eq_true (ok.1 r member)
  unfold projection active object view
  rw [eq]
  obtain ⟨keys, model, allowed⟩ := Union.matched_ok r t.rows _ nd (Row.models r p nd) (ok.2 _ member)
  exact convert_visible _ _ t keys model allowed

def project (s t : Schema) (v : s.Payload) : t.Payload := (s.projection t v).getD t.sample

theorem project_preserves (s t : Schema) (ok : s.accepts t = true) (v : s.Payload) :
    s.projection t v = some (s.project t v) ∧
      Row.visible (s.object v) (t.view (s.project t v)) := by
  obtain ⟨x, h, fields⟩ := projection_total s t ok v
  unfold project
  rw [h]
  exact ⟨rfl, fields⟩

end Schema
end Source.Scalar
