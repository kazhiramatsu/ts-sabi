import Variance

namespace Source.Variance

structure Declaration where
  name : Ident
  params : List Param
  body : Term Param
  deriving DecidableEq

def Declaration.scoped (d : Declaration) : Bool :=
  ((d.body.obligations false).all fun o => decide (o.1 ∈ d.params)) &&
    (d.body.choices.all fun p => decide (p ∈ d.params))

def Declaration.instantiate (d : Declaration) (args : Param → α) : Term α :=
  d.body.subst args

-- The body respects the declared directions simultaneously for all
-- substitutions. The positive theorem is parametric in the assignment
-- relation. The negative witness specializes it to primitive unions.
def Declaration.Correct (d : Declaration) : Prop :=
  ∀ {α : Type} (R : α → α → Prop) (s t : Param → α), Allowed d.params R s t →
    Assignable R (d.instantiate s) (d.instantiate t)

def violation (o : Obligation) : Bool :=
  match o.1.annotation with
  | .covariant => o.2
  | .contravariant => !o.2
  | .invariant | .unannotated => false

private theorem permitted (p : Param) (rev : Bool) {R : α → α → Prop} {a b : α}
    (ok : violation (p,rev) ≠ true) (args : p.annotation.allows R a b) :
    directed rev R a b := by
  cases p with
  | mk name annotation =>
    cases annotation <;> cases rev <;>
      simp [violation, Annotation.allows, directed] at * <;> grind

private theorem comparable (v : Annotation) {R : α → α → Prop} {a b : α}
    (args : v.allows R a b) : R a b ∨ R b a := by
  cases v <;> simp [Annotation.allows] at args <;> grind

structure Witness where
  name : Ident
  parameter : Ident
  reverse : Bool
  deriving DecidableEq, Repr

def Declaration.failure (d : Declaration) : Option Witness :=
  ((d.body.obligations false).find? violation).map fun o => ⟨d.name,o.1.name,!o.2⟩

theorem Declaration.proves (d : Declaration) (scope : d.scoped = true)
    (accepted : d.failure = none) : d.Correct := by
  intro α R s t allowed
  simp only [Declaration.scoped,Bool.and_eq_true] at scope
  apply (d.body.compare_subst R s t false).mpr
  constructor
  · intro o mem
    have declared : o.1 ∈ d.params := of_decide_eq_true (List.all_eq_true.mp scope.1 _ mem)
    have clean : (d.body.obligations false).find? violation = none := by
      simpa only [failure, Option.map_eq_none_iff] using accepted
    exact permitted o.1 o.2 (List.find?_eq_none.mp clean _ mem) (allowed _ declared)
  · intro p mem
    have declared : p ∈ d.params := of_decide_eq_true (List.all_eq_true.mp scope.2 _ mem)
    exact comparable _ (allowed _ declared)

-- A proper inclusion between two concrete TypeScript arguments. The
-- extra number witnesses the failure of assignment in the other direction.
def narrow : Primitive.Ty := .atom .str
def wide : Primitive.Ty := .union (.atom .str) (.atom .num)
def SubtypeOf (s t : Primitive.Ty) := Primitive.assign s t = true

theorem proper : SubtypeOf narrow wide ∧ ¬SubtypeOf wide narrow := by
  refine ⟨by rfl,?_⟩
  intro back
  have impossible := (Primitive.assign_spec wide narrow).mp back .num (Or.inr rfl)
  cases impossible

def Witness.selected (w : Witness) : Param :=
  ⟨w.parameter, if w.reverse then .contravariant else .covariant⟩

def Witness.source (w : Witness) (p : Param) : Primitive.Ty :=
  if p = w.selected ∧ w.reverse = true then wide else narrow

def Witness.target (w : Witness) (p : Param) : Primitive.Ty :=
  if p = w.selected ∧ w.reverse = false then wide else narrow

theorem Witness.allowed (w : Witness) (ps : List Param) :
    Allowed ps SubtypeOf w.source w.target := by
  intro p _
  have same : SubtypeOf narrow narrow := by rfl
  by_cases selected : p = w.selected
  · subst p
    cases rev : w.reverse <;>
      simp [Witness.source, Witness.target, Witness.selected, rev, Annotation.allows, proper.1]
  · simp only [Witness.source, Witness.target, selected, false_and, ite_false]
    cases p.annotation <;> simp [Annotation.allows, same]

def Witness.Replays (w : Witness) (d : Declaration) : Prop :=
  w.name = d.name ∧ w.selected ∈ d.params ∧ Allowed d.params SubtypeOf w.source w.target ∧
    ¬Assignable SubtypeOf (d.instantiate w.source) (d.instantiate w.target)

theorem Witness.refutes {w : Witness} {d : Declaration} (bad : w.Replays d) :
    ¬d.Correct := fun ok => bad.2.2.2 (ok _ _ _ bad.2.2.1)

private theorem rejected (name : Ident) (p : Param) (rev : Bool)
    (bad : violation (p,rev) = true) :
    let w := Witness.mk name p.name (!rev)
    w.selected = p ∧ ¬directed rev SubtypeOf (w.source p) (w.target p) := by
  cases p with
  | mk id annotation =>
    cases annotation <;> cases rev <;>
      simp [violation, Witness.selected, Witness.source, Witness.target, directed, proper.2] at *

theorem Declaration.exposes (d : Declaration) (scope : d.scoped = true)
    {w : Witness} (bad : d.failure = some w) : w.Replays d := by
  obtain ⟨⟨p,rev⟩,found,rfl⟩ := Option.map_eq_some_iff.mp bad
  have mem := List.mem_of_find?_eq_some found
  have invalid := List.find?_some found
  obtain ⟨selected,wrong⟩ := rejected d.name p rev invalid
  refine ⟨rfl,?_,Witness.allowed _ _,?_⟩
  · rw [selected]
    simp only [Declaration.scoped,Bool.and_eq_true] at scope
    exact of_decide_eq_true (List.all_eq_true.mp scope.1 _ mem)
  intro h
  exact wrong (((d.body.compare_subst _ _ _ false).mp h).1 _ mem)

theorem Declaration.failure_iff (d : Declaration) (scope : d.scoped = true) :
    d.failure = none ↔ d.Correct := by
  refine ⟨d.proves scope,?_⟩
  intro h
  cases hit : d.failure with
  | none => rfl
  | some w => exact False.elim (Witness.refutes (d.exposes scope hit) h)

-- Closed structural comparisons against actual primitive unions. This
-- decision procedure does not consult the declared annotation.
def Declaration.assigns (d : Declaration) (s t : Param → Primitive.Ty) : Bool :=
  ((d.body.obligations false).all fun o =>
    if o.2 then Primitive.assign (t o.1) (s o.1) else Primitive.assign (s o.1) (t o.1)) &&
    (d.body.choices.all fun p => Primitive.assign (s p) (t p) || Primitive.assign (t p) (s p))

theorem Declaration.assigns_iff (d : Declaration) (s t : Param → Primitive.Ty) :
    d.assigns s t = true ↔ Assignable SubtypeOf (d.instantiate s) (d.instantiate t) := by
  unfold Assignable Declaration.instantiate
  rw [Term.compare_subst, assigns, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  apply and_congr
  · refine forall_congr' fun o => forall_congr' fun _ => ?_
    cases o.2 <;> simp [directed,SubtypeOf]
  · simp only [SubtypeOf,Bool.or_eq_true]

theorem Witness.rejected {d : Declaration} {w : Witness} (h : w.Replays d) :
    d.assigns w.source w.target = false := by
  cases ans : d.assigns w.source w.target with
  | false => rfl
  | true => exact False.elim (h.2.2.2 ((d.assigns_iff _ _).mp ans))

-- The arbitrary-relation statement is equivalent to testing *all*
-- Primitive.Ty arguments. Completeness uses one proper inclusion, so
-- the reverse implication does not need any bounded enumeration.
theorem Declaration.primitive_iff (d : Declaration) (scope : d.scoped = true) :
    d.Correct ↔ ∀ s t, Allowed d.params SubtypeOf s t → d.assigns s t = true := by
  refine ⟨fun h s t args => (d.assigns_iff s t).mpr (h _ s t args),?_⟩
  intro ok
  apply (d.failure_iff scope).mp
  cases hit : d.failure with
  | none => rfl
  | some w =>
    have bad := Witness.rejected (d.exposes scope hit)
    have good := ok _ _ (w.allowed _)
    rw [bad] at good
    contradiction

-- At the violating leaf of the instantiated structural comparison, the
-- argument which must fit contains a number and its destination does not.
-- In a function parameter the leaf comparison reverses the outer one.
theorem Declaration.lost_number (d : Declaration) {w : Witness} (hit : d.failure = some w) :
    (w.selected,!w.reverse) ∈ d.body.obligations false ∧
    (let s := w.source w.selected
     let t := w.target w.selected
     Primitive.accepts (if w.reverse then s else t) .num ∧
       ¬Primitive.accepts (if w.reverse then t else s) .num) := by
  obtain ⟨⟨p,rev⟩,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have selected := (rejected d.name p rev (List.find?_some found)).1
  constructor
  · simp only [selected, Bool.not_not]
    exact List.mem_of_find?_eq_some found
  · cases rev <;> simp [Witness.source, Witness.target, Primitive.accepts, wide, narrow]

end Source.Variance
