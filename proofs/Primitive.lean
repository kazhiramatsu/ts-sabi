import Std

/- A strict fragment. All values of one primitive have the same observations
   in this language. In particular, there are no literal types or truth tests. -/
namespace Primitive

inductive Atom where
  | str | num | big | bool | sym | null | undef
  deriving DecidableEq

inductive Guard where
  | str | num | big | bool | sym | obj | undef | fn
  deriving DecidableEq

def typeOf : Atom → Guard
  | .str => .str
  | .num => .num
  | .big => .big
  | .bool => .bool
  | .sym => .sym
  | .null => .obj
  | .undef => .undef

inductive Ty where
  | never
  | atom (a : Atom)
  | union (l r : Ty)
  | inter (l r : Ty)
  deriving DecidableEq

def accepts (t : Ty) (v : Atom) : Prop :=
  match t with
  | .never => False
  | .atom a => v = a
  | .union l r => accepts l v ∨ accepts r v
  | .inter l r => accepts l v ∧ accepts r v

def members : Ty → List Atom
  | .never => []
  | .atom a => [a]
  | .union l r => members l ++ members r
  | .inter l r => (members l).filter fun a => (members r).contains a

theorem members_spec (t : Ty) (v : Atom) :
    v ∈ members t ↔ accepts t v := by
  induction t <;> simp_all [members, accepts]

def assign (s t : Ty) : Bool :=
  (members s).all fun v => (members t).contains v

theorem assign_spec (s t : Ty) :
    assign s t = true ↔ ∀ v, accepts s v → accepts t v := by
  simp [assign, List.all_eq_true, members_spec]

theorem assign_trans {a b c : Ty}
    (ab : assign a b = true) (bc : assign b c = true) : assign a c = true :=
  (assign_spec a c).mpr fun v h =>
    (assign_spec b c).mp bc v ((assign_spec a b).mp ab v h)

def narrow (keep : Atom → Bool) : Ty → Ty
  | .never => .never
  | .atom a => if keep a then .atom a else .never
  | .union l r => .union (narrow keep l) (narrow keep r)
  | .inter l r => .inter (narrow keep l) (narrow keep r)

theorem narrow_spec (keep : Atom → Bool) (t : Ty) (v : Atom) :
    accepts (narrow keep t) v ↔ accepts t v ∧ keep v = true := by
  induction t with
  | never => simp [narrow, accepts]
  | atom a =>
    by_cases h : v = a
    · subst v; cases ha : keep a <;> simp [narrow, accepts, ha]
    · cases ha : keep a <;> simp [narrow, accepts, ha, h]
  | union l r hl hr => simp [narrow, accepts, hl, hr, or_and_right]
  | inter l r hl hr => simp [narrow, accepts, hl, hr]; grind

-- The outer types are only used for direct assignments. A finite union of
-- primitives omits objects, so it cannot contain unknown.
inductive TopLevel where
  | plain (t : Ty)
  | any
  | unknown

def compatible : TopLevel → TopLevel → Bool
  | _, .any | _, .unknown => true
  | .any, .plain t => !(members t).isEmpty
  | .unknown, .plain _ => false
  | .plain s, .plain t => assign s t

theorem any_breaks_transitivity :
    ∃ a b c, compatible a b = true ∧ compatible b c = true ∧ compatible a c = false :=
  ⟨.plain (.atom .str), .any, .plain (.atom .num), by decide⟩

end Primitive
