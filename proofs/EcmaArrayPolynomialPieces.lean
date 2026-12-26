import EcmaArrayProductGrid

namespace ECMA.Arrays.Indexed.Pieces

/- Extract sign rules from branch conditions. Once their signs are
   fixed, the selected result is an ordinary polynomial. Only guard
   arithmetic is limited to quadratics in x and a linear term in c. -/
open Threshold Sparse.RangeOps

def asRule : Formula → Option Rule
  | .input => some Rule.item
  | .capture => some Rule.capture
  | .position => some (Rule.constant 0)
  | .literal n => some (Rule.constant n)
  | .neg x => (asRule x).map Rule.negative
  | .add a b => do return (← asRule a).plus (← asRule b)
  | .sub a b => do return (← asRule a).diff (← asRule b)
  | .mul a b => do (← asRule a).times (← asRule b)
  | .branch .. => none

def rules : Formula → Option (List Rule)
  | .neg a => rules a
  | .add a b | .sub a b | .mul a b => do return (← rules a) ++ (← rules b)
  | .branch _ a b t e => do return (← asRule (.sub a b)) :: ((← rules t) ++ (← rules e))
  | _ => some []

def piece (c x : Int) : Formula → Formula
  | .neg a => .neg (piece c x a)
  | .add a b => .add (piece c x a) (piece c x b)
  | .sub a b => .sub (piece c x a) (piece c x b)
  | .mul a b => .mul (piece c x a) (piece c x b)
  | .branch op a b t e =>
    if op.eval (a.value c 0 x) (b.value c 0 x) then piece c x t else piece c x e
  | expr => expr

def width (c x : Nat) : Formula → Nat
  | .capture => c
  | .input => x
  | .neg a => width c x a
  | .add a b | .sub a b | .branch _ _ _ a b => max (width c x a) (width c x b)
  | .mul a b => width c x a + (width c x b - 1)
  | _ => 1

variable {g : Rule} {guards : List Rule} {c x d y : Int}

theorem asRule_correct (expr : Formula) (ok : asRule expr = some g) (c x : Int) :
    g.eval c x = expr.value c 0 x := by
  induction expr generalizing g with
  | input => cases ok; exact Rule.eval_item ..
  | capture => cases ok; exact Rule.eval_capture ..
  | literal | position => cases ok; exact Rule.eval_constant ..
  | neg a ih =>
    obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [Rule.eval_negative,ih h,Formula.value]
  | add a b left right | sub a b left right | mul a b left right =>
    obtain ⟨p,hp,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨q,hq,ret⟩ := Option.bind_eq_some_iff.mp rest
    rw [Formula.value,← left hp,← right hq]
    first
    | exact Rule.eval_times ret c x
    | cases ret; exact Rule.eval_plus ..
    | cases ret; exact Rule.eval_diff ..
  | branch => contradiction

theorem piece_arithmetic (expr : Formula) (c x : Int) : arithmetic (piece c x expr) = true := by
  induction expr with
  | input | capture | position | literal => rfl
  | neg a ih => exact ih
  | add a b left right | sub a b left right | mul a b left right =>
    exact (Bool.and_eq_true ..).mpr ⟨left,right⟩
  | branch => rw [piece]; split <;> assumption

theorem piece_width (expr : Formula) (c x : Int) (a b : Nat) :
    Sampling.width a 1 b (piece c x expr) ≤ width a b expr := by
  induction expr with
  | input | capture | position | literal => exact Nat.le_refl _
  | neg t ih => exact ih
  | add | sub | mul => rw [piece,Sampling.width,width]; omega
  | branch => rw [piece,width]; split <;> omega

theorem piece_correct (expr : Formula) (ok : rules expr = some guards)
    (same : Equivalent guards c x d y) :
    (piece c x expr).value d 0 y = expr.value d 0 y := by
  induction expr generalizing guards with
  | input | capture | position | literal => rfl
  | neg a ih => rw [piece,Formula.value,Formula.value,ih ok same]
  | add a b il ir | sub a b il ir | mul a b il ir =>
    obtain ⟨p,hp,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨q,hq,ret⟩ := Option.bind_eq_some_iff.mp rest
    cases ret
    rw [piece,Formula.value,Formula.value,il hp same.append.1,ir hq same.append.2]
  | branch op a b t e _ _ yes no =>
    obtain ⟨g,hg,afterGuard⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨p,hp,rest⟩ := Option.bind_eq_some_iff.mp afterGuard
    obtain ⟨q,hq,ret⟩ := Option.bind_eq_some_iff.mp rest
    cases ret
    have stable := same g (by simp)
    rw [asRule_correct _ hg,asRule_correct _ hg,Formula.value,Formula.value] at stable
    have tail : Equivalent (p++q) c x d y := fun r h => same r (List.mem_cons_of_mem _ h)
    rw [piece,Formula.value,stable.compare op]
    split
    · exact yes hp tail.append.1
    · exact no hq tail.append.2

end ECMA.Arrays.Indexed.Pieces
