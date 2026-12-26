import Structural
import Nullish

/- A record view carries a product of the variable properties only.
   Discriminants are part of the shape and cannot be forged by an input.
   Reading the view restores all properties in their canonical order. -/
namespace Source.Scalar.Row
open Structural Primitive

def Payload : Shape → Type
  | [] => Unit
  | (_, .big) :: rest => Int × Payload rest
  | (_, .boolean) :: rest => Bool × Payload rest
  | (_, .text) :: rest => List UInt16 × Payload rest
  | (_, .number) :: rest => JSNumber × Payload rest
  | (_, .label _) :: rest | (_, .flag _) :: rest => Payload rest

def sample : (row : Shape) → Payload row
  | [] => ()
  | (_, .big) :: rest => (0, sample rest)
  | (_, .boolean) :: rest => (false, sample rest)
  | (_, .text) :: rest => ([], sample rest)
  | (_, .number) :: rest => (.nan, sample rest)
  | (_, .label _) :: rest | (_, .flag _) :: rest => sample rest

def view : (row : Shape) → Payload row → View
  | [], _ => []
  | (k, .big) :: rest, v => (k, .big v.1) :: view rest v.2
  | (k, .boolean) :: rest, v => (k, .bool v.1) :: view rest v.2
  | (k, .text) :: rest, v => (k, .str v.1) :: view rest v.2
  | (k, .number) :: rest, v => (k, .num v.1) :: view rest v.2
  | (k, .label s) :: rest, v => (k, .str s) :: view rest v
  | (k, .flag b) :: rest, v => (k, .bool b) :: view rest v

def assemble : (row : Shape) → Object → Option (Payload row)
  | [], _ => some ()
  | (k, .big) :: rest, fields => do
    let .big v ← fields k | none
    some (v, ← assemble rest fields)
  | (k, .boolean) :: rest, fields => do
    let .bool v ← fields k | none
    some (v, ← assemble rest fields)
  | (k, .text) :: rest, fields => do
    let .str v ← fields k | none
    some (v, ← assemble rest fields)
  | (k, .number) :: rest, fields => do
    let .num v ← fields k | none
    some (v, ← assemble rest fields)
  | (_, .label _) :: rest, fields | (_, .flag _) :: rest, fields => assemble rest fields

theorem keys (r : Shape) (v : Payload r) :
    (view r v).map Prod.fst = r.map Prod.fst := by
  induction r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k,t⟩ := p
    cases t <;> simp only [view, List.map_cons] <;> exact congrArg (List.cons k) (ih _)

theorem sample_valid (r : Shape) :
    ∀ p ∈ view r (sample r), p.2.Valid := by
  induction r with
  | nil => simp [view]
  | cons p rest ih =>
    obtain ⟨k,t⟩ := p
    cases t <;> simp only [sample, view, List.forall_mem_cons] <;>
      exact ⟨by first | trivial | exact JSText.literal_valid _ | decide, ih⟩

private theorem dropBinding {o : Object} {r : Shape} {v : Payload r} {p : Key × Value}
    (h : ∀ k x, (k,x) ∈ p :: view r v → o k = some x) :
    ∀ k x, (k,x) ∈ view r v → o k = some x :=
  fun k x m => h k x (List.mem_cons_of_mem _ m)

theorem reconstruct (r : Shape) (v : Payload r) (o : Object)
    (contains : ∀ k x, (k,x) ∈ view r v → o k = some x) : assemble r o = some v := by
  induction r with
  | nil => cases v; rfl
  | cons p rest ih =>
    obtain ⟨k,t⟩ := p
    cases t <;> rw [view] at contains <;> rw [assemble]
    all_goals
      have next := ih _ (dropBinding contains)
      first
      | exact next
      | rw [contains _ _ List.mem_cons_self, next]
        rfl

private theorem lift_tail {k : Key} {f : Field} {p : Key × Value} {vs : View}
    (h : ∃ x, (k,x) ∈ vs ∧ Accepts f x) :
    ∃ x, (k,x) ∈ p :: vs ∧ Accepts f x := by
  obtain ⟨x,m,a⟩ := h
  exact ⟨x, List.mem_cons_of_mem _ m, a⟩

theorem accepts_view (r : Shape) (v : Payload r) :
    ∀ k t, (k,t) ∈ r → ∃ x, (k,x) ∈ view r v ∧ Accepts t x := by
  induction r with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨k,t⟩ := p
    intro name f member
    cases t <;> rw [view] <;> rcases List.mem_cons.mp member with eq | tail
    all_goals
      first
      | cases eq; exact ⟨_, List.mem_cons_self, by simp [Accepts]⟩
      | apply lift_tail
        exact ih _ _ _ tail

def visible (o : Object) (vs : View) : Prop :=
  ∀ k x, (k,x) ∈ vs → o k = some x

private theorem add_visible {o : Object} {k : Key} {x : Value} {vs : View}
    (h : o k = some x) (rest : visible o vs) : visible o ((k,x) :: vs) := by
  intro name v member
  rcases List.mem_cons.mp member with eq | tail
  · cases eq; exact h
  · exact rest _ _ tail

theorem realize (r : Shape) (o : Object) (model : Models r o) :
    ∃ v, assemble r o = some v ∧ visible o (view r v) := by
  induction r with
  | nil => exact ⟨(), rfl, by simp [visible, view]⟩
  | cons p rest ih =>
    obtain ⟨k,t⟩ := p
    obtain ⟨x, present, accepts⟩ := model k t List.mem_cons_self
    obtain ⟨v, built, ok⟩ := ih (fun a f h => model a f (List.mem_cons_of_mem _ h))
    cases t <;> cases x <;> simp only [Accepts] at accepts <;> try contradiction
    all_goals
      subst_vars
      rw [assemble]
      first
      | exact ⟨v, built, add_visible present ok⟩
      | rw [present, built]
        exact ⟨_, rfl, add_visible present ok⟩

theorem visible_view (r : Shape) (v : Payload r) (distinct : (r.map Prod.fst).Nodup) :
    visible (fun k => (view r v).lookup k) (view r v) := by
  intro k x m
  have unique := (keys r v).symm ▸ distinct
  exact Structural.lookup_of_mem unique m

theorem models (r : Shape) (v : Payload r) (distinct : (r.map Prod.fst).Nodup) :
    Models r (fun k => (view r v).lookup k) := by
  intro k t member
  obtain ⟨x,h,a⟩ := accepts_view r v k t member
  exact ⟨x, visible_view r v distinct k x h, a⟩

end Source.Scalar.Row
