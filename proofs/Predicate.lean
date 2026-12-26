import Primitive

namespace Primitive

inductive NullTest where
  | null
  | undef
  | either
  deriving DecidableEq

@[simp] def NullTest.check (a : Atom) : NullTest → Bool
  | .null => a == .null
  | .undef => a == .undef
  | .either => a == .null || a == .undef

inductive Expr where
  | test (g : Guard)
  | missing (t : NullTest)
  | lit (b : Bool)
  | neg (e : Expr)
  | both (l r : Expr)
  | either (l r : Expr)
  deriving DecidableEq

def eval (a : Atom) : Expr → Bool
  | .test g => decide (typeOf a = g)
  | .missing t => NullTest.check a t
  | .lit b => b
  | .neg e => !(eval a e)
  | .both l r => eval a l && eval a r
  | .either l r => eval a l || eval a r

structure Predicate where
  domain : Ty
  target : Ty
  body : Expr
  deriving DecidableEq

-- A predicate must also be correct when it returns false.
def Correct (p : Predicate) : Prop :=
  ∀ a, accepts p.domain a → (eval a p.body = true ↔ accepts p.target a)

def disagrees (p : Predicate) (a : Atom) : Bool :=
  eval a p.body != (members p.target).contains a

def counterexample (p : Predicate) : Option Atom :=
  (members p.domain).find? (disagrees p)

theorem agreement (p : Predicate) (a : Atom) :
    disagrees p a = false ↔ (eval a p.body = true ↔ accepts p.target a) := by
  rw [← members_spec, ← List.contains_iff_mem, ← Bool.eq_iff_iff]
  simp [disagrees]

theorem verify (p : Predicate) : counterexample p = none ↔ Correct p := by
  simp [counterexample, List.find?_eq_none, Correct, members_spec, agreement]

theorem refute (p : Predicate) (a : Atom) (h : counterexample p = some a) :
    accepts p.domain a ∧ ¬ (eval a p.body = true ↔ accepts p.target a) := by
  have hm := List.mem_of_find?_eq_some h
  have hd := List.find?_some h
  exact ⟨(members_spec _ _).mp hm, by
    rw [← agreement, hd]; decide⟩

end Primitive

-- Search produces a hint only. The driver checks it again with a kernel proof.
def Primitive.hint (p : Predicate) : String :=
  match counterexample p with
  | none => "ok"
  | some a =>
    let tag := match a with
      | .str => "str"
      | .num => "num"
      | .big => "big"
      | .bool => "bool"
      | .sym => "sym"
      | .null => "null"
      | .undef => "undef"
    s!"{tag} {eval a p.body}"
