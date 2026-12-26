import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Cases

/- Split a conditional inside a pending match or a monadic bind before
   opening the enclosing operation. Each subgoal still carries a proof
   of the corresponding guard. No execution result is trusted. -/
namespace ECMA
open Lean Elab Tactic

elab "split_guard" : tactic => liftMetaTactic fun g => g.withContext do
  let goal ← g.getType
  let some test := goal.find? fun e =>
      (e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 || e.isAppOfArity ``decide 2) &&
        !e.hasLooseBVars
    | throwError "no closed guard to split"
  let offset := if test.isAppOf ``decide then 0 else 1
  let args := test.getAppArgs
  let (yes, no) ← g.byCasesDec args[offset]! args[offset + 1]! `guardCase
  return [yes.mvarId, no.mvarId]

end ECMA
