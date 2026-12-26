import ScalarCalls
import RecordFlow

/- An observation is about one binding. A successful refinement only
   changes its static view. The value on the actual path is checked again
   by restrictValue, including at calls to user-defined predicates. -/
namespace Source.Scalar
open Primitive
variable {ρ : Type}

def global (ds : List Coverage.Decl) (env : Env ρ) (name : List Nat) : Bool :=
  (env name).isNone && !(ds.any fun d => d.name == name)

def lookupValue (ds : List Coverage.Decl) (env : Env ρ) (name : List Nat) : Option (Typed ρ) :=
  if name == letters "null" then some (.union ⟨.null, []⟩ fun _ => Term.ret .null)
  else if name == letters "undefined" && global ds env name then
    some (.union ⟨.undef, []⟩ fun _ => Term.ret .undef)
  else env name

def readTag (units : List UInt16) : Option Guard := nameTag (units.map UInt16.toNat)

private def missingLiteral (globalUndefined : Bool) (x : Expr) : Option NullTest := do
  let .var name := x.ungroup | none
  if name == letters "null" then return .null
  if globalUndefined && name == letters "undefined" then return .undef
  none

structure Missing where
  left : Bool
  positive : Bool
  test : NullTest

def missing (globalUndefined : Bool) (op : Binary) (l r : Expr) : Option Missing := do
  let strict := op == .eq || op == .ne
  guard (strict || op == .looseEq || op == .looseNe)
  let (left, test) ← ((missingLiteral globalUndefined r).map (true, ·)) <|>
    ((missingLiteral globalUndefined l).map (false, ·))
  some ⟨left, op == .eq || op == .looseEq, if strict then test else .either⟩

def Missing.check (m : Missing) (v : Value) : Bool :=
  let b := match m.test with
    | .null => v.same .null
    | .undef => v.same .undef
    | .either => v.nullish
  if m.positive then b else !b

def signedCondition (positive : Bool) (e : Primitive.Expr) : Flow.Condition :=
  Flow.ofExpr (if positive then e else .neg e)

theorem Missing.observed (m : Missing) (v : Value) :
    Flow.may v.tag (m.check v) (signedCondition m.positive (.missing m.test)) = true := by
  rw [signedCondition, Flow.ofExpr_iff]
  cases m with
  | mk _ positive test =>
    cases positive <;> simp [check, Primitive.eval] <;> cases test <;> cases v <;> rfl

def typeCheck (positive : Bool) (g : Guard) (v : Value) : Bool :=
  let b := decide (Primitive.typeOf v.tag = g)
  if positive then b else !b

theorem type_observed (positive : Bool) (g : Guard) (v : Value) :
    Flow.may v.tag (typeCheck positive g v) (signedCondition positive (.test g)) = true := by
  rw [signedCondition, Flow.ofExpr_iff]
  cases positive <;> rfl

def observe (ds : List Coverage.Decl) (resolver : Resolver) (env : Env ρ)
    (key : List Nat) : Expr → Flow.Condition
  | .var x => if x == key then .truth else .unknown
  | .grouped x => observe ds resolver env key x
  | .not x => .negate (observe ds resolver env key x)
  | .binary .andOp l r => .both (observe ds resolver env key l) (observe ds resolver env key r)
  | .binary .orOp l r => .either (observe ds resolver env key l) (observe ds resolver env key r)
  | .binary op l r =>
    match missing (global ds env (letters "undefined")) op l r with
    | some m =>
      if (if m.left then l else r).ungroup == .var key then
        signedCondition m.positive (.missing m.test)
      else .unknown
    | none => .unknown
  | .typeIs positive tag (.var x) =>
    if x == key then ((readTag tag).map fun g => signedCondition positive (.test g)).getD .unknown
    else .unknown
  | .call (.var name) (.argsCons (.var x) .argsNil) =>
    if x == key && (env name).isNone then
      if name == letters "Boolean" && global ds env name then .truth
      else ((resolver.predicate name).map (fun p => Flow.Condition.guard p.target)).getD .unknown
    else .unknown
  | _ => .unknown

def refine (ds : List Coverage.Decl) (resolver : Resolver) (env : Env ρ)
    (test : Expr) (truth : Bool) : Env ρ where
  position := env.position
  current := env.current
  candidates := (env.observing test truth).candidates
  vars key := do
    let v ← env key
    let .union d t := v | return v
    let next := d.refine (observe ds resolver env key test) truth
    if d = next then return v
    return Typed.fromValue next (fun s => Term.restrictValue next.tags (t s))

end Source.Scalar
