import RecordCoercion
import RecordObservation
import ScalarTerms

/- Track literal tests separately for each immutable binding. A condition
   on another value alone cannot exclude any of the possible variants. -/
namespace Source.Scalar
open Structural

private def observedKey (name : List Nat) (expr : Expr) : Option Key := do
  let .field obj k := expr.ungroup | none
  guard (obj.ungroup == .var name)
  return fieldKey k

private def observedEquality (name : List Nat) (x y : Expr) : Option Test := do
  let k ← observedKey name x
  match y.ungroup with
  | .str s => return .equals k (.text s)
  | .bool b => return .equals k (.flag b)
  | _ => none

def recordObservation (name : List Nat) : Expr → Observation
  | .grouped x => recordObservation name x
  | .bool b => .fixed b
  | .not x => .negate (recordObservation name x)
  | .binary .andOp l r => .both (recordObservation name l) (recordObservation name r)
  | .binary .orOp l r => .either (recordObservation name l) (recordObservation name r)
  | .binary op l r =>
    if op == .eq || op == .ne then
      match observedEquality name l r <|> observedEquality name r l with
      | some t => if op == .eq then .literal t else .negate (.literal t)
      | none => .unknown
    else .unknown
  | .typeIs positive tag x =>
    match observedKey name x, nameTag (tag.map UInt16.toNat) with
    | some k, some g => if positive then .typeIs k g else .negate (.typeIs k g)
    | _, _ => .unknown
  | x =>
    match observedKey name x with
    | some k => .literal (.truth k)
    | none => .unknown

def narrowRows (rows : List Shape) (name : List Nat) (test : Expr) (b : Bool) :=
  (recordObservation name test).select b rows

theorem narrow_sublist (rows : List Shape) (name : List Nat) (test : Expr) (b : Bool) :
    (narrowRows rows name test b).Sublist rows :=
  List.filter_sublist

theorem narrow_retains {rows : List Shape} {name : List Nat} {test : Expr} {b : Bool}
    {r : Shape} {o : Object} (mem : r ∈ rows) (model : Models r o)
    (observed : (recordObservation name test).Observed o b) :
    r ∈ narrowRows rows name test b :=
  Observation.retains_row mem model observed

variable {ρ α : Type}

def Env.observing (env : Env ρ) (test : Expr) (b : Bool) : Env ρ :=
  { env with candidates := fun name rows => narrowRows (env.candidates name rows) name test b }

def Env.remaining (env : Env ρ) (obj : Expr) (s : Schema) : List Shape :=
  match obj.ungroup with
  | .var name => env.candidates name s.rows
  | _ => s.rows

theorem Env.observed (env : Env ρ) (name : List Nat) (s : Schema) (test : Expr) (b : Bool) :
    ((env.observing test b).remaining (.var name) s).Sublist (env.remaining (.var name) s) :=
  narrow_sublist _ _ _ _

theorem Env.pushed_candidates (env : Env ρ) (name key : List Nat)
    (v : Typed (ρ × α)) (rows : List Shape) :
    (push env name v).candidates key rows = if key = name then rows else env.candidates key rows :=
  rfl

-- A variable at a typed boundary may have been narrowed further than
-- its declared schema. Check all remaining variants and then check the
-- actual variant again when the expression is evaluated.
def Env.atTarget (env : Env ρ) (name : List Nat) (target : Option Kind)
    (x : Typed ρ) : Option (Typed ρ) := do
  let some (.record dst) := target | return x
  let .record src t := x | return x
  if src == dst || src.accepts dst then return x
  guard (dst.acceptsOn (env.candidates name src.rows))
  return .record dst fun p => Term.bind (t p) (src.checked dst)

theorem Env.checked_observation {env : Env ρ} {name : List Nat} {src dst : Schema}
    {t : ρ → Term src.Payload} (different : src ≠ dst) (partialView : src.accepts dst = false)
    (ok : dst.acceptsOn (env.candidates name src.rows) = true) :
    env.atTarget name (some (.record dst)) (.record src t) =
      some (.record dst fun p => Term.bind (t p) (src.checked dst)) := by
  simp [atTarget, different, partialView, ok, guard]

end Source.Scalar
