import Bridge

open JsSeed

-- Check the *statements* as well as dependencies. The two ASTs are
-- supplied explicitly so a change to "guarded" cannot shorten the goal.
namespace Gates

theorem sound (x : Int) (e : Expr) : Eval x e (run x e) := JsSeed.sound x e
theorem complete {x : Int} {e : Expr} {r : Outcome} : Eval x e r → run x e = r :=
  JsSeed.complete
theorem deterministic {x : Int} {e : Expr} {r s : Outcome} :
    Eval x e r → Eval x e s → r = s := JsSeed.deterministic

theorem guarded_all (x : Int) :
    Eval x (.andThen .input (.divide (.lit 42) .input))
      (.value (if x = 0 then 0 else Int.tdiv 42 x)) :=
  JsSeed.guarded_ok x

theorem eager_at_zero : Eval 0 (.divide (.lit 42) .input) .rangeError :=
  JsSeed.eager_witness

theorem eager_wrong :
    ¬ (∀ x : Int, Eval x (.divide (.lit 42) .input)
      (.value (if x = 0 then 0 else Int.tdiv 42 x))) :=
  JsSeed.eager_refuted

-- Audit the exact two statements exported by the JSCert projection.
theorem short_circuit {S X V E : Type}
    {get : S → X → ShortCircuit.Out S V E → Prop}
    {read : S → X → Option (ShortCircuit.Out S V E)} {truth : V → Bool}
    {s : S} {l r : X} {op : ShortCircuit.Op} {o : ShortCircuit.Out S V E}
    (operand : ∀ s x y, get s x y ↔ read s x = some y) :
    ShortCircuit.Red get truth s (.start op l r) o ↔
      ShortCircuit.run read truth s op l r = some o :=
  ShortCircuit.run_iff operand

theorem and_bridge (x : Int) (l r : Expr) (o : Outcome) :
    ShortCircuit.Red (Bridge.get x) Bridge.truth () (.start .andOp l r) (Bridge.lift o) ↔
      Eval x (.andThen l r) o :=
  Bridge.and_iff x l r o
end Gates

#print axioms Gates.sound
#print axioms Gates.complete
#print axioms Gates.deterministic
#print axioms Gates.guarded_all
#print axioms Gates.eager_at_zero
#print axioms Gates.eager_wrong
#print axioms Gates.short_circuit
#print axioms Gates.and_bridge

private def showResult : Outcome → String
  | .value i => "return:" ++ toString i
  | .rangeError => "throw:RangeError"

-- Finite diagnostics only. No evaluator output is used in a theorem.
#eval show IO Unit from do
  let samples : List Int := [-9007199254740993, -43, -7, -5, -1, 0, 1, 5, 7, 43, 9007199254740993]
  for x in samples do
    for (name, e) in [("guarded", guarded), ("eager", eager)] do
      IO.println s!"obs {name} {x} {showResult (run x e)}"
  -- Exercise each abrupt propagation rule without a new contract.
  for (name, e) in [("andFail", Expr.andThen eager .input),
      ("leftFail", Expr.divide eager (.lit 1)), ("rightFail", Expr.divide (.lit 1) eager)] do
    IO.println s!"obs {name} 0 {showResult (run 0 e)}"

-- Instrumentation for effects of abstract operand reads. The M0 core
-- itself is pure. The log is deliberately retained on an abrupt exit.
private def recordRead (s : String) (x : String × Option Int) :
    Option (ShortCircuit.Out String Int Unit) :=
  some (match x.2 with
    | some i => .ret (s ++ x.1) i
    | none => .thrown (s ++ x.1) ())

#eval show IO Unit from do
  let samples : List (Option Int × Option Int) :=
    [(some 0, some 7), (some (-3), some 7), (some 0, none), (some (-3), none), (none, some 7)]
  for (name, op) in [("and", ShortCircuit.Op.andOp), ("or", ShortCircuit.Op.orOp)] do
    for (pair, i) in samples.zipIdx do
      match ShortCircuit.run recordRead Bridge.truth "" op ("L", pair.1) ("R", pair.2) with
      | some (.ret s v) => IO.println s!"trace {name} {i} {s} return:{v}"
      | some (.thrown s _) => IO.println s!"trace {name} {i} {s} throw:RangeError"
      | none => throw (IO.userError "unexpected incomplete evaluation")
