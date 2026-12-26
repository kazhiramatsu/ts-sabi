import EcmaArrayResidues

namespace ECMA.Arrays.Threshold

/- Arithmetic fragment a*c + b*x*x + d*x + e, where c is the closure
   capture and x is the current array item. Products outside this form
   are rejected, including multiplication of the two variables. -/
open AsyncFunctions (Arithmetic Condition)

def Rule.constant (k : Int) : Rule := ⟨0,⟨0,0,k⟩⟩
def Rule.item : Rule := ⟨0,⟨0,1,0⟩⟩
def Rule.capture : Rule := ⟨1,⟨0,0,0⟩⟩
def Rule.negative (q : Rule) : Rule := ⟨-q.weight,q.fixed.negative⟩
def Rule.plus (p q : Rule) : Rule := ⟨p.weight+q.weight,p.fixed.plus q.fixed⟩
def Rule.diff (p q : Rule) : Rule := p.plus q.negative
def Rule.scale (q : Rule) (k : Int) : Rule := ⟨q.weight*k,q.fixed.scale k⟩

def Rule.scalar (q : Rule) := q.weight = 0 ∧ q.fixed.a = 0 ∧ q.fixed.b = 0
instance (q : Rule) : Decidable q.scalar := by unfold Rule.scalar; infer_instance

def Rule.linear (q : Rule) := q.weight = 0 ∧ q.fixed.a = 0
instance (q : Rule) : Decidable q.linear := by unfold Rule.linear; infer_instance

def Rule.times (p q : Rule) : Option Rule :=
  if p.scalar then some (q.scale p.fixed.d)
  else if q.scalar then some (p.scale q.fixed.d)
  else if p.linear ∧ q.linear then
    some ⟨0,⟨p.fixed.b*q.fixed.b,p.fixed.d*q.fixed.b + p.fixed.b*q.fixed.d,
      p.fixed.d*q.fixed.d⟩⟩
  else none

def compile (env : Ident → Rule) : Arithmetic → Option Rule
  | .var name => some (env name)
  | .big n => some (.constant n)
  | .neg t => (compile env t).map Rule.negative
  | .add l r => do return (← compile env l).plus (← compile env r)
  | .sub l r => do return (← compile env l).diff (← compile env r)
  | .mul l r => do (← compile env l).times (← compile env r)

theorem Rule.eval_constant (n c x : Int) : (constant n).eval c x = n := by
  simp [eval,constant,Quad.eval]

theorem Rule.eval_item (c x : Int) : item.eval c x = x := by simp [item,eval,Quad.eval]

theorem Rule.eval_capture (c x : Int) : capture.eval c x = c := by simp [capture,eval,Quad.eval]

theorem Rule.eval_negative (q : Rule) (c x : Int) :
    q.negative.eval c x = -q.eval c x := by
  rw [negative,eval,eval,Quad.eval_negative,Int.mul_neg]
  omega

theorem Rule.eval_plus (p q : Rule) (c x : Int) :
    (p.plus q).eval c x = p.eval c x + q.eval c x := by
  rw [plus,eval,eval,eval,Quad.eval_plus,Int.mul_add]
  omega

theorem Rule.eval_diff (p q : Rule) (c x : Int) :
    (p.diff q).eval c x = p.eval c x - q.eval c x := by
  rw [diff,eval_plus,eval_negative]
  omega

theorem Rule.eval_scale (q : Rule) (k c x : Int) :
    (q.scale k).eval c x = q.eval c x * k := by
  rw [scale,eval,eval,Quad.eval_scale,Int.add_mul,Int.mul_assoc]

variable {p q t : Rule} {env : Ident → Rule} {s : Effect.Store} {c x : Int}

theorem Rule.eval_scalar (h : p.scalar) (c x : Int) : p.eval c x = p.fixed.d := by
  simp [eval,Quad.eval,h.1,h.2.1,h.2.2]

theorem Rule.eval_times (eq : p.times q = some t) (c x : Int) :
    t.eval c x = p.eval c x * q.eval c x := by
  unfold times at eq
  split at eq
  next left =>
    cases eq
    rw [eval_scale,eval_scalar left,Int.mul_comm]
  next =>
    split at eq
    next right =>
      cases eq
      rw [eval_scale,eval_scalar right]
    next =>
      split at eq
      next linear =>
        cases eq
        simp only [eval,Quad.eval,linear.1.1,linear.1.2,linear.2.1,linear.2.2]
        grind
      contradiction

def Realizes (env : Ident → Rule) (s : Effect.Store) (c x : Int) :=
  ∀ name, (env name).eval c x = s name

theorem compile_correct (map : Realizes env s c x) (a : Arithmetic)
    (ok : compile env a = some p) : p.eval c x = a.eval s := by
  induction a generalizing p with
  | var name => cases ok; exact map name
  | big => cases ok; exact Rule.eval_constant ..
  | neg a ih =>
    obtain ⟨v,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [Rule.eval_negative,ih h,Arithmetic.eval]
  | add a b left right | sub a b left right | mul a b left right =>
    obtain ⟨u,hu,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,hv,ret⟩ := Option.bind_eq_some_iff.mp rest
    rw [Arithmetic.eval,← left hu,← right hv]
    first
    | exact Rule.eval_times ret c x
    | cases ret; exact Rule.eval_plus ..
    | cases ret; exact Rule.eval_diff ..

end ECMA.Arrays.Threshold
