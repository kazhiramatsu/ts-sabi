import Discriminant
import RecordMeet

/- Once keys are aligned, the value list of a projection is a sublist of
   the original fields. No decidable equality on JS payloads is needed. -/
namespace Source.Scalar
open Structural Primitive

private def recover (o : Object) (k : Key) : Key × Value := (k, (o k).getD .undef)

private theorem recover_view {o : Object} {fields : View} (visible : Row.visible o fields) :
    (fields.map Prod.fst).map (recover o) = fields := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id fields]
  apply List.map_congr_left
  rintro ⟨k, v⟩ h
  simp [recover, visible _ _ h]

namespace Schema

def AlignedKeys (s t : Schema) : Prop :=
  ∀ r ∈ s.rows, ∀ q ∈ t.rows,
    (∀ k ∈ q.map Prod.fst, k ∈ r.map Prod.fst) →
    (q.map Prod.fst).Sublist (r.map Prod.fst)

instance (s t : Schema) : Decidable (AlignedKeys s t) := by
  unfold AlignedKeys
  infer_instance

theorem view_keys (s : Schema) (x : s.Payload) :
    s.active x ∈ s.rows ∧ (s.view x).map Prod.fst = (s.active x).map Prod.fst := by
  obtain ⟨r, member, v, h⟩ := s.inspect_row x
  unfold active view
  rw [h]
  exact ⟨member, Row.keys r v⟩

theorem visible (s : Schema) (x : s.Payload) (dist : s.distinct = true) :
    Row.visible (s.object x) (s.view x) := by
  obtain ⟨r, member, v, h⟩ := s.inspect_row x
  simp only [distinct, List.all_eq_true, decide_eq_true_eq] at dist
  unfold object view
  rw [h]
  exact Row.visible_view _ _ (dist r member)

theorem key_subset (s t : Schema) (x : s.Payload) (y : t.Payload)
    (preserved : Row.visible (s.object x) (t.view y)) :
    ∀ k ∈ (t.view y).map Prod.fst, k ∈ (s.view x).map Prod.fst := by
  intro k mem
  obtain ⟨⟨name, value⟩, m, rfl⟩ := List.mem_map.mp mem
  have atKey := preserved _ _ m
  unfold object at atKey
  obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp atKey
  rw [eq]
  simp

def Projects (s t : Schema) (x : s.Payload) (y : t.Payload) : Prop :=
  (∀ o, InUnion s.rows o → InUnion t.rows o) ∧
  s.projection t x = some y ∧ Row.visible (s.object x) (t.view y) ∧
  (t.view y).Sublist (s.view x)

theorem visible_sublist {s t : Schema} (dist : s.distinct = true) (ordered : AlignedKeys s t)
    {x : s.Payload} {y : t.Payload} (fields : Row.visible (s.object x) (t.view y)) :
    (t.view y).Sublist (s.view x) := by
  obtain ⟨src, srcKeys⟩ := s.view_keys x
  obtain ⟨dst, dstKeys⟩ := t.view_keys y
  have aligned := ordered _ src _ dst
  rw [← srcKeys, ← dstKeys] at aligned
  have sub := aligned (key_subset _ _ _ _ fields)
  have mapped := sub.map (recover (s.object x))
  rwa [recover_view fields, recover_view (s.visible x dist)] at mapped

theorem projects (s t : Schema) (ok : s.accepts t = true) (ordered : AlignedKeys s t)
    (x : s.Payload) : s.Projects t x (s.project t x) := by
  obtain ⟨dist, fits⟩ := (s.accepts_iff t).mp ok
  obtain ⟨found, fields⟩ := s.project_preserves t ok x
  exact ⟨fits, found, fields, visible_sublist dist ordered fields⟩

-- Each pair of alternatives must have an empty intersection. This can
-- follow from a literal tag or from distinct primitive field types.
def conflict (r t : Shape) : Bool := (Meet.rows r t).isNone

theorem conflict_disjoint {r t : Shape} (h : conflict r t = true) {o : Object}
    (left : Models r o) (right : Models t o) : False := by
  obtain ⟨_, found, _⟩ := (Meet.rows_iff r t o).mpr ⟨left, right⟩
  simp [conflict, found] at h

def exclusive : Schema → Bool
  | .last _ => true
  | .more r tail => tail.rows.all (conflict r) && tail.exclusive

private theorem models_of_visible (r : Shape) (v : Row.Payload r) (o : Object)
    (h : Row.visible o (Row.view r v)) : Models r o := by
  intro k f mem
  obtain ⟨value, seen, ok⟩ := Row.accepts_view _ v k f mem
  exact ⟨value, h _ _ seen, ok⟩

private theorem excludes_tail {r : Shape} {tail : Schema} (o : Object) (x : Row.Payload r)
    (y : tail.Payload) (incompatible : tail.rows.all (conflict r) = true)
    (left : Row.visible o (Row.view r x)) (right : Row.visible o (tail.view y)) : False := by
  obtain ⟨t, ht, v, eq⟩ := tail.inspect_row y
  unfold view at right
  rw [eq] at right
  exact conflict_disjoint (List.all_eq_true.mp incompatible t ht)
    (models_of_visible r x o left) (models_of_visible t v o right)

theorem visible_unique {s : Schema} (one : s.exclusive = true) {o : Object}
    {x y : s.Payload} (left : Row.visible o (s.view x)) (right : Row.visible o (s.view y)) :
    x = y := by
  induction s with
  | last r =>
    exact Option.some.inj ((Row.reconstruct r x o left).symm.trans (Row.reconstruct r y o right))
  | more r tail ih =>
    rw [exclusive, Bool.and_eq_true] at one
    change Sum (Row.Payload r) tail.Payload at x y
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        exact congrArg Sum.inl (Option.some.inj
          ((Row.reconstruct r a o left).symm.trans (Row.reconstruct r b o right)))
      | inr b => exact (excludes_tail o a b one.1 left right).elim
    | inr a =>
      cases y with
      | inl b => exact (excludes_tail o b a one.1 right left).elim
      | inr b => exact congrArg Sum.inr (ih one.2 left right)

theorem visible_trans {s : Schema} {x : s.Payload} {o : Object} {fields : View}
    (first : Row.visible o (s.view x)) (second : Row.visible (s.object x) fields) :
    Row.visible o fields := by
  intro k v mem
  have found := second k v mem
  unfold object at found
  obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp found
  exact first _ _ (by rw [eq]; simp)

theorem project_self (s : Schema) (nd : s.distinct = true) (one : s.exclusive = true)
    (x : s.Payload) : s.project s x = x := by
  have ok := (s.accepts_iff s).mpr ⟨nd, fun _ h => h⟩
  exact visible_unique one (s.project_preserves s ok x).2 (s.visible x nd)

theorem project_trans (s t u : Schema) (st : s.accepts t = true) (tu : t.accepts u = true)
    (one : u.exclusive = true) (x : s.Payload) :
    t.project u (s.project t x) = s.project u x := by
  have first := (s.project_preserves t st x).2
  have second := (t.project_preserves u tu (s.project t x)).2
  exact visible_unique one (visible_trans first second)
    (s.project_preserves u (accepts_trans st tu) x).2

end Schema
end Source.Scalar
