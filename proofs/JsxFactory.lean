import ObjectLocalSpec

/- Private, stateless JSX function components receive a fresh object
   containing exactly the factory's bigint subtotal. The body is affine
   in reads of that object's value property. No callbacks or deep
   mutation of a supplied object are admitted. -/
namespace ECMA.JSX

abbrev Formula := Objects.Locals.Expr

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
  deriving DecidableEq

def Factory.weight : Factory → Int
  | .classic w | .flag w | .nullable w _ _ => w

def Factory.absent : Factory → Int
  | .classic _ | .flag _ => 0
  | .nullable _ v _ => v

def Factory.dispatch : Factory → Bool
  | .classic _ | .flag _ => false
  | .nullable _ _ enabled => enabled

def Factory.hasFlag : Factory → Bool
  | .flag _ => true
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
