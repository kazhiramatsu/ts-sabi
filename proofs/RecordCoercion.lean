import RecordFields
import Effects

/- Path-sensitive conversion of a record. The accepted argument set may
   be smaller than the declared union, so the operation checks the active
   variant. A failed check cannot construct a value of the target type. -/
namespace Source.Scalar.Schema
open Structural Primitive

theorem realize_row (s : Schema) (r : Shape) (mem : r ∈ s.rows)
    (o : Object) (model : Models r o) :
    ∃ v : s.Payload, s.active v = r ∧ Row.visible o (s.view v) := by
  induction s with
  | last row =>
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨v, _, seen⟩ := Row.realize _ _ model
    exact ⟨v, rfl, seen⟩
  | more row rest ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · obtain ⟨v, _, seen⟩ := Row.realize _ _ model
      exact ⟨Sum.inl v, rfl, seen⟩
    · obtain ⟨v, active, seen⟩ := ih tail
      exact ⟨Sum.inr v, active, seen⟩

theorem unique_representation {s : Schema} (one : s.exclusive = true)
    {o : Object} (member : InUnion s.rows o) :
    ∃ v : s.Payload, Row.visible o (s.view v) ∧
      ∀ w : s.Payload, Row.visible o (s.view w) → w = v := by
  obtain ⟨r, mem, model⟩ := member
  obtain ⟨v, _, seen⟩ := s.realize_row r mem o model
  exact ⟨v, seen, fun _ h => visible_unique one h seen⟩

theorem active_iff {s : Schema} (nd : s.distinct = true) (one : s.exclusive = true)
    (x : s.Payload) {r : Shape} (mem : r ∈ s.rows) :
    Models r (s.object x) ↔ s.active x = r := by
  constructor
  · intro model
    obtain ⟨v, active, seen⟩ := s.realize_row _ mem _ model
    rwa [visible_unique one (s.visible x nd) seen]
  · rintro rfl
    exact (s.active_models x nd).2

def acceptsOn (t : Schema) (rows : List Shape) : Bool :=
  rows.all fun r => Union.fits r t.rows

theorem acceptsOn_iff {s t : Schema} {rows : List Shape}
    (nd : s.distinct = true) (subset : rows ⊆ s.rows) :
    t.acceptsOn rows = true ↔ ∀ o, InUnion rows o → InUnion t.rows o := by
  simp only [distinct, List.all_eq_true, decide_eq_true_eq] at nd
  rw [acceptsOn, List.all_eq_true]
  constructor
  · rintro fits o ⟨r, mem, model⟩
    exact (Union.fits_iff r _ (nd r (subset mem))).mp (fits _ mem) o model
  · intro ok r mem
    exact (Union.fits_iff r _ (nd r (subset mem))).mpr fun o h => ok o ⟨r, mem, h⟩

theorem accepts_branch {s t : Schema} {rows : List Shape} {test : Test} {b : Bool}
    (nd : s.distinct = true) (branch : test.select b s.rows = some rows) :
    t.acceptsOn rows = true ↔ ∀ o, InUnion s.rows o → Test.eval (actual o) test = some b →
        InUnion t.rows o := by
  rw [acceptsOn_iff nd (Test.select_sublist branch).subset]
  simp only [Test.exact_branch branch, and_imp]

def fitsActive (s t : Schema) (x : s.Payload) := Union.fits (s.active x) t.rows

def checked (s t : Schema) (x : s.Payload) : Term t.Payload :=
  if s.fitsActive t x then Term.ret (s.project t x) else Term.fail .projection

theorem active_projection {s t : Schema} {x : s.Payload}
    (nd : s.distinct = true) (ok : s.fitsActive t x = true) :
    s.projection t x = some (s.project t x) ∧ Row.visible (s.object x) (t.view (s.project t x)) := by
  obtain ⟨mem, model⟩ := s.active_models x nd
  simp only [distinct, List.all_eq_true, decide_eq_true_eq] at nd
  obtain ⟨keys, sat, fit⟩ := Union.matched_ok _ _ _ (nd _ mem) model ok
  obtain ⟨y, found, seen⟩ := convert_visible _ _ _ keys sat fit
  change s.projection t x = some y at found
  unfold project
  rw [found]
  exact ⟨rfl, seen⟩

theorem checked_failure (s t : Schema) (x : s.Payload) :
    (s.checked t x).execute = .error .projection ↔ s.fitsActive t x = false := by
  simp [checked, Term.execute_ret, Term.execute_fail, apply_ite Term.execute]

theorem checked_iff {s t : Schema} (nd : s.distinct = true) (one : t.exclusive = true)
    (x : s.Payload) (y : t.Payload) :
    (s.checked t x).execute = .ok y ↔
      (∀ o, Models (s.active x) o → InUnion t.rows o) ∧ Row.visible (s.object x) (t.view y) := by
  have dist := nd
  simp only [distinct, List.all_eq_true, decide_eq_true_eq] at dist
  rw [← Union.fits_iff _ _ (dist _ (s.view_keys x).1)]
  change _ ↔ s.fitsActive t x = true ∧ _
  unfold checked
  split
  · rename_i ok
    have fields := (active_projection nd ok).2
    rw [Term.execute_ret]
    constructor
    · rintro h
      cases h
      exact ⟨ok, fields⟩
    · rintro ⟨_, seen⟩
      rw [visible_unique one fields seen]
  · rename_i fail
    simp [fail, Term.execute_fail]

theorem checked_on {s t : Schema} {rows : List Shape} {x : s.Payload}
    (nd : s.distinct = true) (ordered : AlignedKeys s t)
    (fits : t.acceptsOn rows = true) (mem : s.active x ∈ rows) :
    ∃ y, (s.checked t x).execute = .ok y ∧ Row.visible (s.object x) (t.view y) ∧
      (t.view y).Sublist (s.view x) ∧ (s.Valid x → t.Valid y) := by
  have ok : s.fitsActive t x = true := List.all_eq_true.mp fits _ mem
  have fields := (active_projection nd ok).2
  have sub := visible_sublist nd ordered fields
  exact ⟨_, by rw [checked, ite_eq_left ok, Term.execute_ret], fields, sub,
    fun valid p hp => valid p (sub.subset hp)⟩

end Source.Scalar.Schema
