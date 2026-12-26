import EcmaScope
import EcmaValidity
import EcmaEvaluate

/- Exercise both independent evaluators on the emitted text. The test
   results include errors and operations outside the supported domain. -/
namespace ECMA.NativeTests
open Source Primitive

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 4096

private def sample (s : String) : Program := (read (letters s)).getD []

private def source (body : String) : Program :=
  sample ("export function f(x) { return " ++ body ++ "; }")

private def agree (body : String) (c : Completion) (vs : List Value := []) : Prop :=
  let p := source body
  invoke p 96 [] (letters "f") vs = .done c ∧
    ((findProc p [] (letters "f")).bind fun f => Eval.eval p 2 f vs) = some c

-- An extra argument is evaluated even when the operation ignores it.
-- No conversion of the first argument starts before all arguments
-- finish, and the first abrupt completion wins.
example (v : Value) : agree "Boolean(x, 1n / 0n)" (.error .rangeError) [v] := by
  constructor <;> rfl'
example : agree "Math.abs(1n, 1n / 0n)" (.error .rangeError) := by constructor <;> rfl'
example : agree "Object.is(1n + 1, 1n / 0n)" (.error .typeError) := by constructor <;> rfl'
example : agree "Object.is(1n / 0n, 1n + 1)" (.error .rangeError) := by constructor <;> rfl'
example : agree "Math.max(NaN, 1n)" (.error .typeError) := by constructor <;> rfl'

example : agree "Object.is(NaN, NaN)" (.ok (.bool true)) := by constructor <;> rfl'
example : agree "Object.is(-0, 0)" (.ok (.bool false)) := by constructor <;> rfl'
example : agree "Object.is(Math.min(-0, 0), -0)" (.ok (.bool true)) := by constructor <;> rfl'
example : agree "Object.is(Math.max(-0, 0), 0)" (.ok (.bool true)) := by constructor <;> rfl'
example : agree "Math.sign(-0)" (.ok (.num .negZero)) := by constructor <;> rfl'
example : agree "Math.round(-0.5)" (.ok (.num .negZero)) := by constructor <;> rfl'
example : agree "Math.ceil(-0.5)" (.ok (.num .negZero)) := by constructor <;> rfl'
example : agree "Math.trunc(-0.5)" (.ok (.num .negZero)) := by constructor <;> rfl'
example : agree "BigInt(Math.floor(-0.5))" (.ok (.big (-1))) := by constructor <;> rfl'
example : agree "BigInt(1.5)" (.error .rangeError) := by constructor <;> rfl'
example : agree "Boolean()" (.ok (.bool false)) := by constructor <;> rfl'
example : agree "Number.isNaN(Number(undefined))" (.ok (.bool true)) := by constructor <;> rfl'
example : agree "Number.isFinite(Math.min())" (.ok (.bool false)) := by constructor <;> rfl'
example : agree "Number.isInteger(1n)" (.ok (.bool false)) := by constructor <;> rfl'
example : agree "Number.isSafeInteger(Number(3n))" (.ok (.bool true)) := by constructor <;> rfl'
example : agree "'😀'.length === 2" (.ok (.bool true)) := by constructor <;> rfl'
example : agree "x.length" (.error .typeError) [.null] := by constructor <;> rfl'

-- An unsupported string conversion cannot prove either a normal or
-- exceptional outcome. The reader still recognizes the expression.
example : (source "BigInt('12')").isEmpty = false := by decide +kernel
example : invoke (source "BigInt('12')") 96 [] (letters "f") [] = .unsupported := by rfl'
example (p : Program) (ρ : Env) (c : Completion) :
    ¬ Red p (.eval ρ (.prim .bigInt [.lit (.str [49, 50])]) []) c := by
  intro h
  have eq := (native_red_iff ρ .bigInt [.str [49, 50]]).mp h
  cases eq

-- A direct call inside an argument still contributes its call edge,
-- lexical obligations, literals and transition cost to the caller.
private def nested := sample
  "function helper(x) {return x;} export function f(x) {return Boolean(helper(x));}"

example : Closed nested := by decide +kernel
example : Scoped nested := by decide +kernel
example : LiteralsValid nested := by decide +kernel
example : Bounded nested := by decide +kernel
example (v : Value) : Invokes nested [] (letters "f") [v] (.ok (.bool (truthy v))) := by
  apply invoke_sound (n := 32)
  rfl'

example : ¬ Bounded (sample "function f(x) {return Boolean(f(x));}") := by decide +kernel
example : ¬ Scoped [⟨[], [], true, [1], [], .prim .boolean [.var [2]]⟩] := by decide +kernel
example : ¬ LiteralsValid
    [⟨[], [], true, [1], [], .prim .boolean [.lit (.num (.ord (2^64)))]⟩] := by decide +kernel

end ECMA.NativeTests
