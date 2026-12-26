import ScalarTerms
import Membership
import Integral
import Extremum

/- Resolve only unshadowed standard built-ins. Arguments are terms, so
   evaluation still takes place in order at the call site. -/
namespace Source.Scalar
open Primitive

variable {ρ : Type}

private def convert (name : List Nat) (x : Typed ρ) : Option (Typed ρ) := do
  if name == letters "Boolean" then return .bool x.condition
  if name == letters "Number" then
    match x with
    | .big t => return .num fun s => Term.unary (t s) JSNumber.fromBig
    | .num _ => return x
    | _ => none
  else if name == letters "BigInt" then
    match x with
    | .num t => return .big fun s => Term.toBig (t s)
    | .big _ => return x
    | _ => none
  else none

private def numberTest (name : List Nat) : Option (JSNumber → Bool) :=
  if name == letters "isNaN" then some JSNumber.isNaN
  else if name == letters "isFinite" then some JSNumber.isFinite
  else if name == letters "isInteger" then some JSNumber.isInteger
  else if name == letters "isSafeInteger" then some JSNumber.isSafeInteger
  else none

private def mathUnary (name : List Nat) : Option (JSNumber → JSNumber) :=
  if name == letters "abs" then some JSNumber.absolute
  else if name == letters "sign" then some JSNumber.signum
  else if name == letters "floor" then some (JSNumber.toIntegral .floor)
  else if name == letters "ceil" then some (JSNumber.toIntegral .ceil)
  else if name == letters "round" then some (JSNumber.toIntegral .nearest)
  else if name == letters "trunc" then some (JSNumber.toIntegral .trunc)
  else none

def extremes (high : Bool) (xs : List (ρ → Term JSNumber)) : ρ → Term JSNumber :=
  match xs with
  | [] => fun _ => Term.ret (JSNumber.bound high)
  | x :: rest => rest.foldl (fun acc y s =>
      Term.binary (acc s) (y s) (JSNumber.extreme high)) x

private def math (name : List Nat) (args : List (Typed ρ)) : Option (Typed ρ) := do
  if name == letters "min" || name == letters "max" then
    let xs ← args.mapM fun x => match x with
      | .num t => some t
      | _ => none
    return .num (extremes (name == letters "max") xs)
  let [.num t] := args | none
  let op ← mathUnary name
  some (.num fun s => Term.unary (t s) op)

def native (root member : List Nat) (args : List (Typed ρ)) : Option (Typed ρ) := do
  if member.isEmpty then
    let [x] := args | none
    return ← convert root x
  if root == letters "Number" then
    let [.num t] := args | none
    let op ← numberTest member
    return .bool fun s => Term.unary (t s) op
  if root == letters "Math" then return ← math member args
  guard (root == letters "Object" && member == letters "is")
  match args with
  | [.num x, .num y] => some (.bool fun s => Term.binary (x s) (y s) JSNumber.same)
  | [x, y] => do
    let l ← x.boxed
    let r ← y.boxed
    some (.bool fun s => Term.binary (l s) (r s) Value.identical)
  | _ => none

def resolveNative (ds : List Coverage.Decl) (env : Env ρ) (root member : List Nat)
    (args : List (Typed ρ)) : Option (Typed ρ) := do
  guard ((env root).isNone && !(ds.any fun d => d.name == root))
  native root member args

theorem global_shadow (ds : List Coverage.Decl) (env : Env ρ) (d : Coverage.Decl)
    (h : d ∈ ds) (member : List Nat) (args : List (Typed ρ)) :
    resolveNative ds env d.name member args = none := by
  have : ds.any (fun other => other.name == d.name) = true :=
    List.any_eq_true.mpr ⟨d, h, by simp⟩
  simp [resolveNative, this, guard]

theorem local_shadow (ds : List Coverage.Decl) (env : Env ρ) (root member : List Nat)
    (args : List (Typed ρ)) (x : Typed ρ) (h : env root = some x) :
    resolveNative ds env root member args = none := by
  simp [resolveNative, h, guard]

end Source.Scalar
