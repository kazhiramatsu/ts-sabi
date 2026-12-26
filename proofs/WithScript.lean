import WithEnvironment

namespace ECMA.Objects.WithEnv
open Locals (Affine)

-- The assignment target does not depend on the integer stored in it.
-- This also holds after an inherited property has become an own property.
def Family (s : Int → State) :=
  Affine (fun x => (s x).lexical) ∧ Affine (fun x => (s x).field.getD 0) ∧
    ∀ x, (s x).active = (s 0).active

private theorem constant (n : Int) : Affine (fun _ => n) := fun _ => by simp
private theorem argument : Affine (fun x => x) := fun _ => by simp

theorem Family.assign {s : Int → State} (g : Family s) (e : Formula) :
    Family (fun x => (s x).assign e) := by
  refine ⟨?_,?_,fun x => ((s x).preserves e).1.trans ((g.2.2 x).trans ((s 0).preserves e).1.symm)⟩
  · cases selected : (s 0).active
    · have h (x : Int) : (s x).active = false := (g.2.2 x).trans selected
      simp only [fun x => ((s x).outer e (h x)).1]
      exact e.affine g.1 (constant 0)
    · have h (x : Int) : (s x).active = true := (g.2.2 x).trans selected
      simp only [fun x => ((s x).shadow e (h x)).1]
      exact g.1
  · cases selected : (s 0).active
    · have h (x : Int) : (s x).active = false := (g.2.2 x).trans selected
      simp only [State.field,fun x => ((s x).outer e (h x)).2,
        fun x => ((s x).preserves e).2.2.1]
      exact g.2.1
    · have h (x : Int) : (s x).active = true := (g.2.2 x).trans selected
      have eq (x : Int) : ((s x).assign e).field.getD 0 = e.eval ((s x).field.getD 0) 0 := by
        rw [State.field, ((s x).shadow e (h x)).2, State.current, ite_eq_left (h x)]
        rfl
      simp only [eq]
      exact e.affine g.2.1 (constant 0)

theorem Family.run {s : Int → State} (g : Family s) (es : List Formula) :
    Family (fun x => (s x).run es) := by
  induction es generalizing s with
  | nil => exact g
  | cons e es ih => exact ih (g.assign e)

theorem State.presence (s : State) (es : List Formula) :
    (s.run es).field.isSome = s.field.isSome := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => exact (ih (s.assign e)).trans (s.preserves e).2.1

def lexicalOnly : Formula → Bool
  | .input | .lit _ => true
  | .value => false
  | .scale _ e => lexicalOnly e
  | .add l r | .sub l r => lexicalOnly l && lexicalOnly r

theorem unused (e : Formula) (ok : lexicalOnly e = true) (x y z : Int) :
    e.eval x y = e.eval x z := by
  induction e with
  | input | lit => rfl
  | value => contradiction
  | scale _ _ ih => exact congrArg _ (ih ok)
  | add _ _ ih jh | sub _ _ ih jh =>
    rw [lexicalOnly,Bool.and_eq_true] at ok
    simp only [Locals.Expr.eval,ih ok.1,jh ok.2]

structure File where
  name : List Nat
  start : Formula
  own : Option Formula
  parent : Option Formula
  mask : Option Bool
  updates : List Formula
  result : Formula
  expected : Formula
  deriving DecidableEq

def File.initial (f : File) (x : Int) : State :=
  ⟨f.start.eval x 0, f.own.map fun e => e.eval x 0,
    f.parent.map fun e => e.eval x 0, f.mask⟩

def File.final (f : File) (x : Int) := (f.initial x).run f.updates

def File.ready (f : File) := f.own.isSome || f.parent.isSome || lexicalOnly f.result

def File.answer (f : File) (x : Int) :=
  f.result.eval (f.final x).lexical ((f.final x).field.getD 0)

def File.wanted (f : File) (x : Int) := f.expected.eval x 0

theorem File.initial_family (f : File) : Family f.initial := by
  refine ⟨f.start.affine argument (constant 0),?_,?_⟩
  · cases h : f.own with
    | some e => simpa [initial,State.field,h] using e.affine argument (constant 0)
    | none =>
      cases j : f.parent with
      | none => simpa [initial,State.field,h,j] using constant 0
      | some e => simpa [initial,State.field,h,j] using e.affine argument (constant 0)
  · intro x
    cases h : f.own <;> cases j : f.parent <;> simp [initial,State.active,State.field,h,j]

theorem File.affine (f : File) : Affine f.answer := by
  have h := f.initial_family.run f.updates
  exact f.result.affine h.1 h.2.1

theorem File.exact (f : File) (base : f.answer 0 = f.wanted 0) (unit : f.answer 1 = f.wanted 1)
    (x : Int) : f.answer x = f.wanted x := by
  have target : Affine f.wanted := f.expected.affine argument (constant 0)
  rw [f.affine x,base,unit,← target x]

-- Read both bindings after the block has restored the enclosing lexical
-- environment. An absent property never supplies an implicit bigint.
private def finish (e : Formula) (lexical : Int) : Action Int := do
  let field ← lookup
  match field with
  | .prim (.big n) => return e.eval lexical n
  | .prim .undef => if lexicalOnly e then ret (e.eval lexical 0) else unsupported
  | _ => unsupported

def File.invoke (f : File) (x : Int) : Action Int := fun h =>
  (execute f.updates (f.initial x).lexical >>= finish f.result) ((f.initial x).heap h)

def File.outcome (f : File) (x : Int) (h : Heap) : Finish Int :=
  ⟨(f.final x).heap h,.ok (f.answer x),(f.initial x).events f.updates⟩

theorem File.executed (f : File) (ok : f.ready = true) (x : Int) (h : Heap) :
    f.invoke x h = some (f.outcome x h) := by
  have present : (f.final x).field.isSome || lexicalOnly f.result := by
    rw [final,State.presence]
    cases a : f.own <;> cases b : f.parent <;>
      simp [ready,initial,State.field,a,b] at ok ⊢ <;> assumption
  have done : finish f.result (f.final x).lexical ((f.final x).heap h) =
      some ⟨(f.final x).heap h,.ok (f.answer x),[]⟩ := by
    have r := read_field (f.final x) h
    cases p : (f.final x).field with
    | none =>
      simp [p] at present r
      apply bind_ok r
      simp [present,answer,p]
      rfl
    | some n =>
      simp [p] at r
      apply bind_ok r
      simp [answer,p,Val.big]
      rfl
  have run := bind_ok (next := finish f.result) (WithEnv.executed (f.initial x) h f.updates) done
  rw [List.append_nil] at run
  exact run

end ECMA.Objects.WithEnv
