import ObjectLocalSpec

/- Private, stateless JSX function components receive a fresh object
   containing exactly the factory's bigint subtotal. The body is affine
   in reads of that object's value property. No callbacks or deep
   mutation of a supplied object are admitted. -/
namespace ECMA.JSX

abbrev Formula := Objects.Locals.Expr

/- For an arbitrary expression in the affine fragment, recover both
   coefficients and the constant. This lets symbolic substitution stay
   linear in the sizes of its arguments even when a callback mentions
   its accumulator or current child many times. -/
def Formula.bias (e : Formula) : Int := e.eval 0 0
def Formula.first (e : Formula) : Int := e.eval 1 0 - Formula.bias e
def Formula.second (e : Formula) : Int := e.eval 0 1 - Formula.bias e

private theorem Formula.separate (e : Formula) (a b : Int) :
    e.eval a b = e.eval a 0 + e.eval 0 b - e.eval 0 0 := by
  induction e with
  | input | value | lit => simp [Objects.Locals.Expr.eval]
  | add l r ih jh | sub l r ih jh =>
    simp only [Objects.Locals.Expr.eval]
    omega
  | scale k e ih =>
    simp only [Objects.Locals.Expr.eval]
    rw [ih, Int.mul_sub, Int.mul_add]

theorem Formula.expand (e : Formula) (a b : Int) :
    e.eval a b = a * Formula.first e + (b * Formula.second e + Formula.bias e) := by
  have left : Objects.Locals.Affine (fun x => e.eval x 0) :=
    e.affine (f := fun t => t) (g := fun _ => 0) (fun _ => by simp) (fun _ => by simp)
  have right : Objects.Locals.Affine (fun x => e.eval 0 x) :=
    e.affine (f := fun _ => 0) (g := fun t => t) (fun _ => by simp) (fun _ => by simp)
  have ha := left a
  have hb := right b
  dsimp only at ha hb
  rw [Formula.separate e a b]
  unfold Formula.first Formula.second Formula.bias
  omega

def Formula.compose (e a b : Formula) : Formula :=
  .add (.scale (Formula.first e) a)
    (.add (.scale (Formula.second e) b) (.lit (Formula.bias e)))

theorem Formula.compose_eval (e a b : Formula) (x y : Int) :
    (Formula.compose e a b).eval x y = e.eval (a.eval x y) (b.eval x y) := by
  rw [Formula.expand e]
  simp only [Formula.compose, Objects.Locals.Expr.eval,
    Int.mul_comm (Formula.first e), Int.mul_comm (Formula.second e)]

structure Component where
  name : Ident
  parameter : Ident
  body : Formula
  deriving DecidableEq

def Component.invoke (f : Component) (total : Int) : Int :=
  f.body.eval 0 total

def Component.summary (f : Component) (arg : Formula) : Formula :=
  .add (.lit (f.invoke 0)) (.scale (f.invoke 1 - f.invoke 0) arg)

theorem Component.exact (c : Component) (e : Formula) (x : Int) :
    (c.summary e).eval x 0 = c.invoke (e.eval x 0) := by
  have linear : Objects.Locals.Affine c.invoke :=
    c.body.affine (f := fun _ => 0) (g := fun t => t)
      (fun _ => by simp) (fun _ => by simp)
  change c.invoke 0 + (c.invoke 1 - c.invoke 0) * e.eval x 0 = _
  rw [linear (e.eval x 0), Int.mul_comm (c.invoke 1 - c.invoke 0)]

-- Both the multiplier and the null-props branch belong to the module.
-- Only the dispatching factory accepts function-valued first arguments.
inductive Factory where
  | classic (weight : Int)
  | flag (weight : Int)
  | nullable (weight absent : Int) (dispatch : Bool)
  | affine (callback : Formula) (absent : Int) (dispatch flag : Bool)
  deriving DecidableEq

def Factory.weight : Factory → Int
  | .classic w | .flag w | .nullable w _ _ => w
  | .affine body .. => Formula.first body

def Factory.gain : Factory → Int
  | .affine body .. => Formula.second body
  | _ => 1

def Factory.bias : Factory → Int
  | .affine body .. => Formula.bias body
  | _ => 0

def Factory.step (f : Factory) (a b : Int) :=
  match f with
  | .affine body .. => body.eval a b
  | _ => a * f.weight + b

def Factory.combine (f : Factory) (a b : Formula) : Formula :=
  match f with
  | .affine body .. => Formula.compose body a b
  | _ => .add (.scale f.weight a) b

theorem Factory.step_eq (f : Factory) (a b : Int) :
    f.step a b = a * f.weight + (b * f.gain + f.bias) := by
  cases f with
  | affine body => exact Formula.expand body a b
  | _ => simp [step, gain, bias]

theorem Factory.combine_eval (f : Factory) (a b : Formula) (x y : Int) :
    (f.combine a b).eval x y = f.step (a.eval x y) (b.eval x y) := by
  cases f with
  | affine body => exact Formula.compose_eval body a b x y
  | _ => simp [combine, step, Objects.Locals.Expr.eval, Int.mul_comm]

def Factory.absent : Factory → Int
  | .classic _ | .flag _ => 0
  | .nullable _ v _ | .affine _ v _ _ => v

def Factory.dispatch : Factory → Bool
  | .classic _ | .flag _ => false
  | .nullable _ _ enabled | .affine _ _ enabled _ => enabled

def Factory.hasFlag : Factory → Bool
  | .flag _ => true
  | .affine _ _ _ hasActive => hasActive
  | _ => false

inductive Callee where
  | intrinsic (name : Ident)
  | fragment
  | component (fn : Component)
  | member (fn : Component)
  deriving DecidableEq

structure Tag where
  factory : Factory
  target : Callee
  deriving DecidableEq

def Tag.string (tag : Tag) : Ident :=
  match tag.target with
  | .intrinsic name => name
  | .fragment => Source.letters "fragment"
  | .component f | .member f => f.name

def Tag.finish (tag : Tag) (total : Int) : Int :=
  match tag.target with
  | .component f | .member f => f.invoke total
  | _ => total

def Tag.summary (tag : Tag) (total : Formula) : Formula :=
  match tag.target with
  | .component f | .member f => f.summary total
  | _ => total

theorem Tag.exact (tag : Tag) (total : Formula) (x : Int) :
    (tag.summary total).eval x 0 = tag.finish (total.eval x 0) := by
  cases tag with
  | mk _ target =>
    cases target with
    | intrinsic | fragment => rfl
    | component f | member f => exact f.exact total x

end ECMA.JSX
