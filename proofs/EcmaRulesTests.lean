import EcmaRead
import EcmaScope
import EcmaValidity
import EcmaEvaluate

/- The expressions are closed test data. The interpreter consumes the
   JavaScript itself, without a TypeScript signature or evaluation oracle. -/
namespace ECMA.Tests
open Source Primitive
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def sample (s : String) : Program := (read (letters s)).getD []

private def runText (body : String) (args : List Value := []) :=
  invoke (sample ("export function f(x) { return " ++ body ++ "; }")) 64 [] (letters "f") args

example : runText "0n && (1n / 0n)" = .done (.ok (.big 0)) := by rfl'
example : runText "1n && (1n / 0n)" = .done (.error .rangeError) := by rfl'
example : runText "1n || (1n % 0n)" = .done (.ok (.big 1)) := by rfl'
example : runText "0n ?? (1n % 0n)" = .done (.ok (.big 0)) := by rfl'
example : runText "undefined ?? 9n" = .done (.ok (.big 9)) := by rfl'
example : runText "null ?? 2n" = .done (.ok (.big 2)) := by rfl'
example : runText "1n + 1" = .done (.error .typeError) := by rfl'
example : runText "(-7n / 3n)" = .done (.ok (.big (-2))) := by rfl'
example : runText "(-7n % 3n)" = .done (.ok (.big (-1))) := by rfl'
example : runText "NaN === NaN" = .done (.ok (.bool false)) := by rfl'
example : runText "-0 === 0" = .done (.ok (.bool true)) := by rfl'
example : runText "-0" = .done (.ok (.num .negZero)) := by rfl'
example : runText "x" = .done (.ok .undef) := by rfl'
example (v w : Value) : runText "x" [v, w] = .done (.ok v) := by rfl'
example : runText "true ? 1n : (1n / 0n)" = .done (.ok (.big 1)) := by rfl'
example : runText "(1n + 1) * (1n / 0n)" = .done (.error .typeError) := by rfl'
example : runText "(1n / 0n) * (1n + 1)" = .done (.error .rangeError) := by rfl'

private def two (args : String) := sample (
  "function first(x, y) {return x;} export function f() {return first(" ++ args ++ ");}")

-- Unused arguments still evaluate, from left to right. The first abrupt
-- completion prevents both the remaining argument and the body from running.
example : invoke (two "0n, 1n / 0n") 64 [] (letters "f") [] = .done (.error .rangeError) := by rfl'
example : invoke (two "1n + 1, 1n / 0n") 64 [] (letters "f") [] = .done (.error .typeError) := by rfl'
example : invoke (two "1n / 0n, 1n + 1") 64 [] (letters "f") [] = .done (.error .rangeError) := by rfl'

private def locals := sample
  "function add(x) { const y = 2n; return x + y; } export const f = (y) => add(y) - y;"

example : Closed locals := by decide +kernel
example : Scoped locals := by decide +kernel
example : Bounded locals := by decide +kernel
example : LiteralsValid locals := by decide +kernel
example (x : Int) : Invokes locals [] (letters "f") [.big x] (.ok (.big 2)) := by
  have h : invoke locals 32 [] (letters "f") [.big x] = .done (.ok (.big (x + 2 - x))) := by rfl'
  rw [show x + 2 - x = 2 by omega] at h
  exact invoke_sound h

-- Resource limits, unsupported coercions, and JavaScript errors differ.
example : invoke locals 0 [] (letters "f") [.big 1] = .outOfFuel := by rfl'
example : runText "'a' - 1n" = .unsupported := by rfl'
example : runText "x / 0n" [.big 5] = .done (.error .rangeError) := by rfl'

end ECMA.Tests
