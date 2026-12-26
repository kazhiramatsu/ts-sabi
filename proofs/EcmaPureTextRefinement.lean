import EcmaPureTextContract
import EcmaPureContract

/- Compatibility with the stronger untyped isolation check. Its old
   conclusions apply to arbitrary arguments. In that domain moving the
   length check to dispatch is unobservable, even during an unfinished
   prefix or a call with the wrong arity. -/
namespace ECMA.Purity.Text
open Primitive

mutual
  private theorem old_expr (e : Expr) (good : Purity.check e = true) : check e = true := by
    cases e with
    | lit | var => rfl
    | una _ e => exact old_expr e good
    | bin _ a b | bind _ a b =>
      simp only [Purity.check,Bool.and_eq_true] at good
      simp [check,old_expr a good.1,old_expr b good.2]
    | cond c a b =>
      simp only [Purity.check,Bool.and_eq_true] at good
      simp [check,old_expr c good.1.1,old_expr a good.1.2,old_expr b good.2]
    | call _ args => exact old_args args good
    | prim op args =>
      simp only [Purity.check,Bool.and_eq_true] at good
      have allowed : permitted op args = true := by
        cases op <;> first | rfl | exact Bool.noConfusion good.1
      simp [check,allowed,old_args args good.2]

  private theorem old_args (es : List Expr) (good : Purity.arguments es = true) :
      arguments es = true := by
    cases es with
    | nil => rfl
    | cons e es =>
      simp only [Purity.arguments,Bool.and_eq_true] at good
      simp [arguments,old_expr e good.1,old_args es good.2]
end

variable {p : Program} {f : Proc} {vs : List Value} {s t : State}
    {c : Completion} {i : Nat}

theorem approved_of_isolated (iso : Isolated p) : Approved p :=
  fun f member => old_expr f.body (iso f member)

theorem Certified.of_strict (cert : Purity.Certified p) : Certified p :=
  ⟨cert.closed,cert.scope,approved_of_isolated cert.isolated,cert.bounded⟩

private theorem later (path : Scope.Visited p f vs s) (head : Step p s t) :
    Scope.Visited p f vs t := by
  rcases path with rfl | earlier
  · exact .inr (.single head)
  · exact .inr (.tail earlier head)

theorem strict_prefix (closed : Closed p) (scope : Scoped p) (iso : Isolated p)
    (member : f ∈ p) (vs : List Value) {σ : Type} (host : Host σ) (w : σ) (fuel : Nat) :
    execute p host fuel (start f vs) w = Purity.execute p host fuel (start f vs) w := by
  suffices ∀ s, Scope.Visited p f vs s →
      execute p host fuel s w = Purity.execute p host fuel s w from this _ (.inl rfl)
  induction fuel with
  | zero => intros; rfl
  | succ n ih =>
    intro s path
    have strict := Purity.no_access closed scope iso member path
    simp only [execute,Purity.execute,strict,internal_of_strict strict,
      Bool.false_eq_true,ite_false]
    cases final s with
    | some => rfl
    | none =>
      cases hit : tick p s with
      | none => rfl
      | some t => exact ih t (later path (tick_step hit))

theorem clean_of_isolated (closed : Closed p) (scope : Scoped p) (iso : Isolated p)
    (member : f ∈ p) (ran : Red p (start f vs) c) : CleanRun p (start f vs) c := by
  suffices ∀ s, Red p s c → Scope.Visited p f vs s → CleanRun p s c from this _ ran (.inl rfl)
  clear ran
  intro s reduced
  induction reduced with
  | done => exact fun _ => .done
  | abrupt => exact fun _ => .abrupt
  | step head _ ih =>
    intro path
    exact .step (internal_of_strict (Purity.no_access closed scope iso member path))
      head (ih (later path head))

theorem applies_iff (strict : Purity.Certified p) : Applies p i vs c ↔ ECMA.Applies p i vs c := by
  refine ⟨Applies.forget,?_⟩
  rintro ⟨f,slot,found,ran⟩
  exact ⟨f,slot,found,clean_of_isolated strict.closed strict.scope strict.isolated
    (List.mem_of_getElem? slot) ran⟩

theorem always_iff (strict : Purity.Certified p) : Always p i vs c ↔ Purity.Always p i vs c :=
  (Certified.of_strict strict).always.trans ((applies_iff strict).trans strict.always.symm)

end ECMA.Purity.Text
