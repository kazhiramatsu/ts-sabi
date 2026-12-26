import RecordUnion

/- Intersect required properties. For the supported field types a
   nonempty intersection always equals one of its operands. -/
namespace Structural.Meet
open Primitive

def field (a b : Field) : Option Field :=
  if covers a b then some a else if covers b a then some b else none

theorem field_iff (a b : Field) (v : Value) :
    (∃ f, field a b = some f ∧ Accepts f v) ↔ Accepts a v ∧ Accepts b v := by
  unfold field
  split
  · rename_i h
    simp [iff_self_and]
    exact (covers_iff a b).mp h v
  split
  · rename_i h
    simp [iff_and_self]
    exact (covers_iff b a).mp h v
  · cases a <;> cases b <;> simp_all [covers] <;> cases v <;> simp_all [Accepts] <;> grind

def put (k : Key) (f : Field) : Shape → Option Shape
  | [] => some [(k, f)]
  | (name, g) :: rest =>
    if k = name then (field f g).map fun h => (k, h) :: rest
    else (put k f rest).map fun tail => (name, g) :: tail

theorem put_keys (k : Key) (f : Field) (s r : Shape) (ok : put k f s = some r) (key : Key) :
    key ∈ r.map Prod.fst ↔ key = k ∨ key ∈ s.map Prod.fst := by
  induction s generalizing r with
  | nil => cases ok; simp
  | cons p s ih =>
    obtain ⟨name, g⟩ := p
    rw [put] at ok
    split at ok
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ok
      subst name
      simp
    · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp ok
      simp only [List.map_cons, List.mem_cons, ih _ ht]
      grind

theorem put_distinct (k : Key) (f : Field) (s r : Shape) (ok : put k f s = some r)
    (nd : (s.map Prod.fst).Nodup) : (r.map Prod.fst).Nodup := by
  induction s generalizing r with
  | nil => cases ok; simp
  | cons p s ih =>
    obtain ⟨name, g⟩ := p
    simp only [List.map_cons, List.nodup_cons] at nd
    rw [put] at ok
    split at ok
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ok
      subst name
      exact List.nodup_cons.mpr nd
    · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp ok
      rw [List.map_cons, List.nodup_cons, put_keys _ _ _ _ ht]
      exact ⟨by grind, ih _ ht nd.2⟩

theorem put_iff (k : Key) (f : Field) (s : Shape) (o : Object) :
    (∃ r, put k f s = some r ∧ Models r o) ↔
      (∃ x, o k = some x ∧ Accepts f x) ∧ Models s o := by
  induction s with
  | nil => simp [put, Union.cons_models]
  | cons p s ih =>
    obtain ⟨name, g⟩ := p
    rw [put, Union.cons_models]
    split
    · subst name
      constructor
      · rintro ⟨r, made, model⟩
        obtain ⟨h, combine, rfl⟩ := Option.map_eq_some_iff.mp made
        obtain ⟨⟨x, present, ok⟩, tail⟩ := Union.cons_models.mp model
        obtain ⟨left, right⟩ := (field_iff _ _ x).mp ⟨_, combine, ok⟩
        exact ⟨⟨_, present, left⟩, ⟨_, present, right⟩, tail⟩
      · rintro ⟨⟨x, present, left⟩, ⟨y, found, right⟩, tail⟩
        rw [present] at found
        cases found
        obtain ⟨h, combine, ok⟩ := (field_iff _ _ _).mpr ⟨left, right⟩
        exact ⟨(k, h) :: s, by rw [combine]; rfl,
          Union.cons_models.mpr ⟨⟨_, present, ok⟩, tail⟩⟩
    · constructor
      · rintro ⟨r, made, model⟩
        obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp made
        obtain ⟨head, rest⟩ := Union.cons_models.mp model
        obtain ⟨one, two⟩ := ih.mp ⟨_, ht, rest⟩
        exact ⟨one, head, two⟩
      · rintro ⟨one, head, two⟩
        obtain ⟨tail, ht, rest⟩ := ih.mpr ⟨one, two⟩
        exact ⟨(name, g) :: tail, by rw [ht]; rfl, Union.cons_models.mpr ⟨head, rest⟩⟩

def rows : Shape → Shape → Option Shape
  | [], t => some t
  | (k, f) :: rest, t => (rows rest t).bind (put k f)

theorem rows_iff (s t : Shape) (o : Object) :
    (∃ r, rows s t = some r ∧ Models r o) ↔ Models s o ∧ Models t o := by
  induction s with
  | nil => simp [rows, Models]
  | cons p s ih =>
    obtain ⟨k, f⟩ := p
    rw [rows, Union.cons_models, and_assoc, ← ih]
    constructor
    · rintro ⟨r, made, model⟩
      obtain ⟨base, hb, hr⟩ := Option.bind_eq_some_iff.mp made
      obtain ⟨head, rest⟩ := (put_iff _ _ _ _).mp ⟨_, hr, model⟩
      exact ⟨head, base, hb, rest⟩
    · rintro ⟨head, base, hb, rest⟩
      obtain ⟨r, hr, model⟩ := (put_iff _ _ _ _).mpr ⟨head, rest⟩
      exact ⟨r, by rw [hb, Option.bind_some, hr], model⟩

theorem rows_distinct {s t r : Shape} (ok : rows s t = some r)
    (nd : (t.map Prod.fst).Nodup) : (r.map Prod.fst).Nodup := by
  induction s generalizing r with
  | nil => cases ok; exact nd
  | cons p s ih =>
    obtain ⟨k, f⟩ := p
    obtain ⟨base, hb, hr⟩ := Option.bind_eq_some_iff.mp ok
    exact put_distinct k f base r hr (ih hb)

theorem disjoint_iff (s t : Shape) (nd : (t.map Prod.fst).Nodup) :
    rows s t = none ↔ ∀ o, Models s o → Models t o → False := by
  constructor
  · intro miss o left right
    obtain ⟨_, found, _⟩ := (rows_iff _ _ o).mpr ⟨left, right⟩
    rw [miss] at found
    contradiction
  · intro disjoint
    cases h : rows s t with
    | none => rfl
    | some r =>
      obtain ⟨left, right⟩ := (rows_iff s t _).mp
        ⟨_, h, test_models r (rows_distinct h nd) .boolean⟩
      exact (disjoint _ left right).elim

end Structural.Meet
