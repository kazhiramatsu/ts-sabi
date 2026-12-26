import EcmaArrayIndexedLine
import EcmaArrayPolynomialSearch

namespace ECMA.Arrays.Indexed

/- Specialize all branches at the first index in a half-open interval.
   An interval free of internal cuts has the same branch selection
   throughout for all possible captures and elements. -/
open Sparse.RangeOps

def Formula.supported : Formula → Bool
  | .neg a => a.supported
  | .add a b | .sub a b | .mul a b => a.supported && b.supported
  | .branch _ a b t e => (guardLine a b).isSome && t.supported && e.supported
  | _ => true

def Formula.cuts : Formula → List Nat
  | .neg a => a.cuts
  | .add a b | .sub a b | .mul a b => a.cuts ++ b.cuts
  | .branch _ a b t e =>
    ((guardLine a b).toList.flatMap Line.cuts ++ t.cuts) ++ e.cuts
  | _ => []

def Formula.specialize (l : Nat) : Formula → Formula
  | .neg a => .neg (a.specialize l)
  | .add a b => .add (a.specialize l) (b.specialize l)
  | .sub a b => .sub (a.specialize l) (b.specialize l)
  | .mul a b => .mul (a.specialize l) (b.specialize l)
  | .branch op a b t e =>
    if op.eval (a.value 0 l 0) (b.value 0 l 0) then t.specialize l else e.specialize l
  | other => other

variable {l h i : Nat} {xs ys : List Nat}

theorem NoCuts.parts (ok : NoCuts l h (xs ++ ys)) : NoCuts l h xs ∧ NoCuts l h ys :=
  ⟨fun b mem => ok b (List.mem_append_left ys mem),
    fun b mem => ok b (List.mem_append_right xs mem)⟩

theorem Formula.specialized (expr : Formula) (l : Nat) :
    arithmetic (expr.specialize l) = true := by
  induction expr with
  | input | position | literal | capture => rfl
  | neg a ih => exact ih
  | add a b left right | sub a b left right | mul a b left right =>
    exact (Bool.and_eq_true ..).mpr ⟨left,right⟩
  | branch _ _ _ _ _ _ _ yes no =>
    rw [specialize]
    split <;> assumption

theorem Formula.specialize_at (expr : Formula) (ok : expr.supported = true)
    (lo : l ≤ i) (hi : i < h) (stable : NoCuts l h expr.cuts) (c x : Int) :
    (expr.specialize l).value c i x = expr.value c i x := by
  induction expr with
  | input | position | literal | capture => rfl
  | neg a ih => rw [specialize,value,value,ih ok stable]
  | add a b left right | sub a b left right | mul a b left right =>
    rw [supported,Bool.and_eq_true] at ok
    rw [cuts] at stable
    rw [specialize,value,value,left ok.1 stable.parts.1,right ok.2 stable.parts.2]
  | branch op a b t e _ _ yes no =>
    rw [supported,Bool.and_eq_true,Bool.and_eq_true] at ok
    obtain ⟨line,guardEq⟩ := Option.isSome_iff_exists.mp ok.1.1
    rw [cuts,guardEq] at stable
    have safe : NoCuts l h line.cuts := by simpa using stable.parts.1.parts.1
    have guard := guard_stable op guardEq lo hi safe c x
    rw [value,guard,specialize]
    split
    · exact yes ok.1.2 stable.parts.1.parts.2
    · exact no ok.2 stable.parts.2

end ECMA.Arrays.Indexed
