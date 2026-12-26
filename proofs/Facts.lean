import Predicate
import Lean

namespace Primitive

-- Read literal constants from the TypeFacts impl. Reject an ambiguous name or
-- a change in representation instead of using an old copy of a numeric value.
private def source := include_str "../crates/types/src/flags.rs"

elab "rustFact% " name:ident : term => do
  let [_, rest] := source.splitOn "impl TypeFacts {" | throwError "expected one TypeFacts impl"
  let body := (rest.splitOn "\n}").head!
  let key := "pub const " ++ name.getId.toString ++ ": Self = Self("
  let [_, tail] := body.splitOn key | throwError "expected exactly one {name}"
  let some value := (tail.splitOn ");").head!.toNat? | throwError "invalid {name}"
  unless value < 2^31 do throwError "expected a nonnegative i32"
  return Lean.mkNatLit value

-- Strict primitive rows from get_type_facts_worker in checker/src/facts.rs.
def facts : Atom → Nat
  | .str => rustFact% STRING_STRICT_FACTS
  | .num => rustFact% NUMBER_STRICT_FACTS
  | .big => rustFact% BIG_INT_STRICT_FACTS
  | .bool => rustFact% BOOLEAN_STRICT_FACTS
  | .sym => rustFact% SYMBOL_STRICT_FACTS
  | .null => rustFact% NULL_FACTS
  | .undef => rustFact% UNDEFINED_FACTS

def positive : Guard → Nat
  | .str => rustFact% TYPEOF_EQ_STRING
  | .num => rustFact% TYPEOF_EQ_NUMBER
  | .big => rustFact% TYPEOF_EQ_BIG_INT
  | .bool => rustFact% TYPEOF_EQ_BOOLEAN
  | .sym => rustFact% TYPEOF_EQ_SYMBOL
  | .obj => rustFact% TYPEOF_EQ_OBJECT
  | .undef => rustFact% EQ_UNDEFINED
  | .fn => rustFact% TYPEOF_EQ_FUNCTION

def negative : Guard → Nat
  | .str => rustFact% TYPEOF_NE_STRING
  | .num => rustFact% TYPEOF_NE_NUMBER
  | .big => rustFact% TYPEOF_NE_BIG_INT
  | .bool => rustFact% TYPEOF_NE_BOOLEAN
  | .sym => rustFact% TYPEOF_NE_SYMBOL
  | .obj => rustFact% TYPEOF_NE_OBJECT
  | .undef => rustFact% NE_UNDEFINED
  | .fn => rustFact% TYPEOF_NE_FUNCTION

def keep (g : Guard) (branch : Bool) (a : Atom) : Bool :=
  (facts a &&& (if branch then positive g else negative g)) != 0

theorem keep_spec (g : Guard) (branch : Bool) (a : Atom) :
    keep g branch a = true ↔ decide (typeOf a = g) = branch := by
  cases g <;> cases branch <;> cases a <;> decide

theorem typeof_spec (g : Guard) (b : Bool) (t : Ty) (v : Atom) :
    accepts (narrow (keep g b) t) v ↔ accepts t v ∧ decide (typeOf v = g) = b := by
  rw [narrow_spec, keep_spec]

def nullMask (b : Bool) : NullTest → Nat
  | .null => if b then rustFact% EQ_NULL else rustFact% NE_NULL
  | .undef => if b then rustFact% EQ_UNDEFINED else rustFact% NE_UNDEFINED
  | .either => if b then rustFact% EQ_UNDEFINED_OR_NULL else rustFact% NE_UNDEFINED_OR_NULL

theorem missing_spec (t : NullTest) (b : Bool) (a : Atom) :
    ((facts a &&& nullMask b t) != 0) = true ↔ NullTest.check a t = b := by
  cases t <;> cases b <;> cases a <;> decide

-- A compound boolean guard can also be evaluated by selecting fact masks
-- for each branch. Negation swaps polarities, including under && and ||.
def matchesBranch (v : Atom) (b : Bool) : Expr → Bool
  | .test g => keep g b v
  | .missing t => (facts v &&& nullMask b t) != 0
  | .lit c => c == b
  | .neg e => matchesBranch v (!b) e
  | .both l r =>
    if b then matchesBranch v b l && matchesBranch v b r
    else matchesBranch v b l || matchesBranch v b r
  | .either l r =>
    if b then matchesBranch v b l || matchesBranch v b r
    else matchesBranch v b l && matchesBranch v b r

theorem branch_spec (e : Expr) (v : Atom) (b : Bool) :
    matchesBranch v b e = true ↔ eval v e = b := by
  induction e generalizing b with
  | test g => exact keep_spec g b v
  | missing t => exact missing_spec t b v
  | lit c => simp [matchesBranch, eval]
  | neg e ih => cases b <;> simp [matchesBranch, eval, ih]
  | both l r hl hr | either l r hl hr =>
    cases b <;> simp [matchesBranch, eval, hl, hr] <;> grind

def selected (p : Predicate) := narrow (fun a => matchesBranch a true p.body) p.domain

-- Compare a predicate's positive branch with the target restricted to its
-- domain. Both inclusions are necessary, including for a false negative.
theorem predicate_spec (p : Predicate) :
    Correct p ↔ assign (selected p) p.target = true ∧
      assign (.inter p.domain p.target) (selected p) = true := by
  simp only [Correct, assign_spec, selected, narrow_spec, branch_spec, accepts]
  grind

end Primitive
