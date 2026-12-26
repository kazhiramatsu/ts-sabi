import RecordCoercion

/- Inclusion between views can be tested using actual, valid payloads.
   If coverage fails, the logical countermodel gives a payload whose own
   visible properties already refute the target. -/
namespace Source.Scalar.Schema
open Structural Primitive

theorem exclusive_iff {s : Schema} (nd : s.distinct = true) :
    s.exclusive = true ↔
      ∀ o (x y : s.Payload), s.Valid x → s.Valid y →
        Row.visible o (s.view x) → Row.visible o (s.view y) → x = y := by
  constructor
  · exact fun one _ _ _ _ _ a b => visible_unique one a b
  · induction s with
    | last r => exact fun _ => rfl
    | more r tail ih =>
      intro unique
      have tailND : tail.distinct = true := (Bool.and_eq_true ..).mp nd |>.2
      rw [exclusive, Bool.and_eq_true, List.all_eq_true]
      constructor
      · intro t mem
        unfold conflict
        cases h : Meet.rows r t with
        | none => rfl
        | some q =>
          have dt := tailND
          simp only [distinct, List.all_eq_true, decide_eq_true_eq] at dt
          let o := Union.witness q []
          have valid : ∀ k x, o k = some x → x.Valid := Union.witness_valid q []
          have both := Union.witness_models (Meet.rows_distinct h (dt _ mem)) []
          obtain ⟨left, right⟩ := (Meet.rows_iff _ _ o).mp ⟨_, h, both⟩
          obtain ⟨x, _, vx⟩ := Row.realize r o left
          obtain ⟨y, _, vy⟩ := tail.realize_row t mem o right
          have impossible := unique o (Sum.inl x) (Sum.inr y)
            (fun p hp => valid _ _ (vx _ _ hp)) (fun p hp => valid _ _ (vy _ _ hp)) vx vy
          cases impossible
      · apply ih tailND
        intro o x y hx hy vx vy
        exact Sum.inr.inj (unique o (Sum.inr x) (Sum.inr y) hx hy vx vy)

theorem models_trans {s : Schema} {v : s.Payload} {o : Object} {r : Shape}
    (visible : Row.visible o (s.view v)) (model : Models r (s.object v)) : Models r o := by
  intro key f mem
  obtain ⟨x, read, accepted⟩ := model key f mem
  unfold object at read
  obtain ⟨l, rest, eq, _⟩ := List.lookup_eq_some_iff.mp read
  exact ⟨x, visible key x (by rw [eq]; simp), accepted⟩

theorem valid_counterexample {s t : Schema} {rows : List Shape}
    (nd : s.distinct = true) (subset : rows ⊆ s.rows) (failed : t.acceptsOn rows = false) :
    ∃ v : s.Payload, s.Valid v ∧ s.active v ∈ rows ∧ ¬ InUnion t.rows (s.object v) := by
  simp only [distinct, List.all_eq_true, decide_eq_true_eq] at nd
  rw [← Bool.not_eq_true, acceptsOn, List.all_eq_true] at failed
  obtain ⟨r, bad⟩ := Classical.not_forall.mp failed
  have mem := Classical.byContradiction fun h => bad (fun m => (h m).elim)
  have reject : Union.covered r t.rows = false := by
    rw [← Bool.not_eq_true]
    intro yes
    exact bad fun _ => by simp [Union.fits, yes]
  obtain ⟨o, model, valid, outside⟩ := Union.countermodel _ _ (nd _ (subset mem)) reject
  obtain ⟨v, active, seen⟩ := s.realize_row _ (subset mem) _ model
  refine ⟨v, fun p hp => valid _ _ (seen _ _ hp), active.symm ▸ mem, ?_⟩
  rintro ⟨q, member, sat⟩
  exact outside ⟨q, member, models_trans seen sat⟩

theorem covers_valid_iff {s t : Schema} {rows : List Shape}
    (nd : s.distinct = true) (subset : rows ⊆ s.rows) :
    t.acceptsOn rows = true ↔
      ∀ v : s.Payload, s.Valid v → s.active v ∈ rows → InUnion t.rows (s.object v) := by
  constructor
  · intro ok v _ mem
    exact (acceptsOn_iff nd subset).mp ok _ ⟨_, mem, (s.active_models v nd).2⟩
  · intro included
    cases eq : t.acceptsOn rows with
    | true => rfl
    | false =>
      obtain ⟨v, valid, mem, miss⟩ := valid_counterexample nd subset eq
      exact (miss (included v valid mem)).elim

theorem accepts_valid_iff {s t : Schema} (nd : s.distinct = true) :
    s.accepts t = true ↔ ∀ v : s.Payload, s.Valid v → InUnion t.rows (s.object v) := by
  rw [accepts, Bool.and_eq_true, and_iff_right nd]
  change t.acceptsOn s.rows = true ↔ _
  rw [covers_valid_iff nd (fun _ h => h)]
  exact ⟨fun h v valid => h _ valid (s.view_keys v).1, fun h v valid _ => h _ valid⟩

theorem checked_total_iff {s t : Schema} {rows : List Shape}
    (nd : s.distinct = true) (subset : rows ⊆ s.rows) (ordered : AlignedKeys s t) :
    t.acceptsOn rows = true ↔
      ∀ v : s.Payload, s.Valid v → s.active v ∈ rows →
        ∃ y, (s.checked t v).execute = .ok y ∧ t.Valid y ∧ (t.view y).Sublist (s.view v) := by
  constructor
  · intro ok v valid mem
    obtain ⟨y, read, _, sub, preserved⟩ := checked_on nd ordered ok mem
    exact ⟨y, read, preserved valid, sub⟩
  · intro success
    rw [acceptsOn, List.all_eq_true]
    intro r mem
    obtain ⟨v, valid, active⟩ := s.inhabit_row r (subset mem)
    subst r
    obtain ⟨y, read, _, _⟩ := success _ valid mem
    change s.fitsActive t v = true
    cases eq : s.fitsActive t v with
    | true => rfl
    | false =>
      rw [(checked_failure ..).mpr eq] at read
      contradiction

theorem checked_branch_iff {s t : Schema} {test : Test} {b : Bool} {rows : List Shape}
    (nd : s.distinct = true) (ordered : AlignedKeys s t)
    (branch : test.select b s.rows = some rows) :
    t.acceptsOn rows = true ↔
      ∀ v : s.Payload, s.Valid v → Test.eval (actual (s.object v)) test = some b →
        ∃ y, (s.checked t v).execute = .ok y ∧ t.Valid y ∧ (t.view y).Sublist (s.view v) := by
  rw [checked_total_iff nd (Test.select_sublist branch).subset ordered]
  simp only [active_narrowed _ _ nd branch]

theorem branch_counterexample {s t : Schema} {test : Test} {b : Bool} {rows : List Shape}
    (nd : s.distinct = true) (branch : test.select b s.rows = some rows)
    (failed : t.acceptsOn rows = false) :
    ∃ v : s.Payload, s.Valid v ∧ Test.eval (actual (s.object v)) test = some b ∧
      ¬ InUnion t.rows (s.object v) ∧ (s.checked t v).execute = .error .projection := by
  obtain ⟨v, valid, mem, bad⟩ := valid_counterexample nd (Test.select_sublist branch).subset failed
  refine ⟨v, valid, (active_narrowed _ _ nd branch).mp mem, bad, ?_⟩
  rw [checked_failure, ← Bool.not_eq_true]
  intro ok
  have source := (s.active_models v nd).2
  simp only [distinct, List.all_eq_true, decide_eq_true_eq] at nd
  exact bad ((Union.fits_iff _ _ (nd _ (s.view_keys v).1)).mp ok _ source)

end Source.Scalar.Schema
