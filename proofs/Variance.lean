import Primitive

/- Explicit TypeScript variance on structurally matched instantiations.
   Records have distinct required fields. Ordinary function parameters
   are strict. Method parameters and the result of a method callback
   allow either direction when the compared types are related.
   Invariance requires both type-argument directions, even when the body
   would permit a less restrictive rule. -/
namespace Source.Variance

abbrev Ident := List Nat

inductive Annotation where
  | covariant | contravariant | invariant | unannotated
  deriving DecidableEq, Repr

structure Param where
  name : Ident
  annotation : Annotation
  deriving DecidableEq, Repr

def Annotation.allows (v : Annotation) (R : α → α → Prop) (a b : α) : Prop :=
  match v with
  | .covariant => R a b
  | .contravariant => R b a
  | .invariant => R a b ∧ R b a
  -- No annotation is being checked at this parameter. Keep it fixed,
  -- with its reflexive assignment, without assuming inferred invariance.
  | .unannotated => a = b ∧ R a a

def Allowed (ps : List Param) (R : α → α → Prop) (s t : Param → α) : Prop :=
  ∀ p ∈ ps, p.annotation.allows R (s p) (t p)

-- Parameter names of *functions* do not affect assignability. Property
-- names and type variables are different constructors, even if spelled
-- the same way. Substitution acts only on a bound type variable.
inductive Term (α : Type) where
  | slot (v : α)
  | flexible (v : α)
  | fixed (name : Ident)
  | empty
  | argument (ty rest : Term α)
  | arrow (params result : Term α)
  | property (name : Ident) (readOnly : Bool) (ty rest : Term α)
  | method (name : Ident) (params result rest : Term α)
  | record (fields : Term α)
  deriving DecidableEq

def Term.subst (f : α → β) : Term α → Term β
  | .slot p => .slot (f p)
  | .flexible p => .flexible (f p)
  | .fixed n => .fixed n
  | .empty => .empty
  | .argument t ts => .argument (t.subst f) (ts.subst f)
  | .arrow ps r => .arrow (ps.subst f) (r.subst f)
  | .property k ro t ts => .property k ro (t.subst f) (ts.subst f)
  | .method k ps r ts => .method k (ps.subst f) (r.subst f) (ts.subst f)
  | .record fields => .record (fields.subst f)

theorem Term.subst_comp (e : Term α) (f : α → β) (g : β → γ) :
    (e.subst f).subst g = e.subst (g ∘ f) := by
  induction e <;> simp_all [subst]

def directed (rev : Bool) (R : α → α → Prop) (s t : α) : Prop :=
  if rev then R t s else R s t

-- We compare substitutions into the same template. Therefore arities,
-- field names and modifiers agree, and no width comparison is needed.
def Term.compare (R : α → α → Prop) (rev : Bool) : Term α → Term α → Prop
  | .slot s, .slot t => directed rev R s t
  | .flexible s, .flexible t => R s t ∨ R t s
  | .fixed s, .fixed t => s = t
  | .empty, .empty => True
  | .argument s ss, .argument t ts => compare R rev s t ∧ compare R rev ss ts
  | .arrow ps r, .arrow qs u => compare R (!rev) ps qs ∧ compare R rev r u
  | .property k ro s ss, .property l rw t ts =>
    k = l ∧ ro = rw ∧ compare R rev s t ∧ compare R rev ss ts
  | .method k ps r ss, .method l qs u ts =>
    k = l ∧ compare R (!rev) ps qs ∧ compare R rev r u ∧ compare R rev ss ts
  | .record a, .record b => compare R rev a b
  | _, _ => False

def Assignable (R : α → α → Prop) := Term.compare R false

theorem Term.reverse (R : α → α → Prop) (s t : Term α) (rev : Bool) :
    Term.compare R (!rev) s t ↔ Term.compare R rev t s := by
  induction s generalizing t rev <;> cases t <;>
    simp only [Term.compare, iff_self]
  · cases rev <;> simp [directed]
  · exact or_comm
  · exact eq_comm
  · rename_i a b ha hb t ts
    rw [ha, hb]
  · rename_i a b ha hb t u
    rw [ha, hb]
  · rename_i k ro a b ha hb l rw t ts
    rw [ha, hb, eq_comm (a := k), eq_comm (a := ro)]
  · rename_i k a b c ha hb hc l t u ts
    rw [ha, hb, hc, eq_comm (a := k)]
  · rename_i fields ih t
    rw [ih]

theorem arrow_iff (R : α → α → Prop) (ps r qs u : Term α) :
    Assignable R (.arrow ps r) (.arrow qs u) ↔ Assignable R qs ps ∧ Assignable R r u := by
  unfold Assignable
  rw [Term.compare, Term.reverse]

-- The method argument must be comparable. Even a bivariant parameter
-- cannot relate unrelated types. Its result is still strictly covariant.
theorem method_iff (R : α → α → Prop) (k : Ident) (a b : α) (r u : Term α) :
    Assignable R (.method k (.argument (.flexible a) .empty) r .empty)
      (.method k (.argument (.flexible b) .empty) u .empty) ↔
      (R a b ∨ R b a) ∧ Assignable R r u := by
  simp [Assignable,Term.compare]

-- Function-valued properties never inherit the method exemption.
theorem function_property_iff (R : α → α → Prop) (k : Ident) (ro : Bool)
    (a b : α) (r u : Term α) :
    Assignable R (.property k ro (.arrow (.argument (.slot a) .empty) r) .empty)
      (.property k ro (.arrow (.argument (.slot b) .empty) u) .empty) ↔
      R b a ∧ Assignable R r u := by
  simp [Assignable,Term.compare,directed]

-- A method callback receives its inputs covariantly relative to the
-- outer method. Only the callback result gets a choice of direction.
theorem method_callback_iff (R : α → α → Prop) (k : Ident) (ps qs : Term α)
    (a b : α) (r u : Term α) :
    Assignable R (.method k (.argument (.arrow ps (.flexible a)) .empty) r .empty)
      (.method k (.argument (.arrow qs (.flexible b)) .empty) u .empty) ↔
      Assignable R ps qs ∧ (R a b ∨ R b a) ∧ Assignable R r u := by
  simp [Assignable,Term.compare,and_assoc]

-- Each strict obligation records one type argument and the direction in which
-- that argument must be assignable at that particular leaf.
abbrev Obligation := Param × Bool

def Term.obligations (rev : Bool) : Term Param → List Obligation
  | .slot p => [(p,rev)]
  | .fixed _ | .empty | .flexible _ => []
  | .argument a b | .property _ _ a b => a.obligations rev ++ b.obligations rev
  | .arrow a b => a.obligations (!rev) ++ b.obligations rev
  | .method _ a b c => a.obligations (!rev) ++ b.obligations rev ++ c.obligations rev
  | .record fields => fields.obligations rev

def Term.choices : Term Param → List Param
  | .flexible p => [p]
  | .fixed _ | .empty | .slot _ => []
  | .argument a b | .property _ _ a b | .arrow a b => a.choices ++ b.choices
  | .method _ a b c => a.choices ++ b.choices ++ c.choices
  | .record fields => fields.choices

theorem Term.compare_subst (e : Term Param) (R : α → α → Prop) (s t : Param → α)
    (rev : Bool) :
    Term.compare R rev (e.subst s) (e.subst t) ↔
      (∀ o ∈ e.obligations rev, directed o.2 R (s o.1) (t o.1)) ∧
      (∀ p ∈ e.choices, R (s p) (t p) ∨ R (t p) (s p)) := by
  induction e generalizing rev <;>
    simp_all only [Term.subst, Term.compare, Term.obligations, Term.choices, List.forall_mem_append,
      List.forall_mem_singleton, true_and, and_true, List.not_mem_nil, false_implies, implies_true] <;>
    grind

end Source.Variance
