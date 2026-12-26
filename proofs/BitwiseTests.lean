import BitLaws
import JavaScript
import SourceCalls
import EcmaRead
import EcmaEvaluate

namespace BitwiseTests
open Source Scalar

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

private def typed (body : String) := letters
  ("export function f(x: bigint): bigint { return " ++ body ++ "; }")

private def output (body : String) := letters
  ("export function f(x) { return " ++ body ++ "; }")

private def decls := (declarationsOf (typed "x")).getD []
private def evalTS (expr : String) (x : Int) := Scalar.invoke (typed expr) decls 0 [.big x]
private def evalJS (expr : String) (x : Int) :=
  let p := (ECMA.read (output expr)).getD []
  ECMA.invoke p 96 [] (letters "f") [.big x]

-- Exponentiation associates to the right, shifts to the left. The
-- sign on the left of ** needs grouping. Comments cannot join tokens.
example : evalTS "x ** 3n ** 2n" 2 = some (.ok (.big 512)) := by rfl'
example : evalJS "x ** 3n ** 2n" 2 = .done (.ok (.big 512)) := by rfl'
example : evalTS "(-x) ** 3n" 2 = some (.ok (.big (-8))) := by rfl'
example : evalJS "(-x) ** 3n" 2 = .done (.ok (.big (-8))) := by rfl'
example : evalTS "x << 2n + 1n >> 1n" (-1) = some (.ok (.big (-4))) := by rfl'
example : evalJS "x << 2n + 1n >> 1n" (-1) = .done (.ok (.big (-4))) := by rfl'
example : evalTS "~x & 7n | x ^ 5n" 4 = some (.ok (.big 3)) := by rfl'
example : evalJS "~x & 7n | x ^ 5n" 4 = .done (.ok (.big 3)) := by rfl'
example : evalTS "x ** -1n" 0 = some (.error .exponent) := by rfl'
example : evalJS "x ** -1n" 0 = .done (.error .rangeError) := by rfl'
example : evalJS "x >>> 1n" 2 = .done (.error .typeError) := by rfl'
example : evalTS "x >>> 1n" 2 = none := by rfl'
example : evalTS "x >> -2n" (-1) = some (.ok (.big (-4))) := by rfl'
example : evalJS "x >> -2n" (-1) = .done (.ok (.big (-4))) := by rfl'

private def rejects (expr : String) : Bool :=
  (evalTS expr 0).isNone && (ECMA.read (output expr)).isNone

example : ["-x ** 2n", "~x ** 2n", "x * * 2n", "x */**/* 2n",
    "x < /* gap */ < 2n", "x > > 2n", "x >> > 2n"].all rejects := by decide +kernel

private def source := typed "x ^ 7n & 3n"
private def replay (body : String) :=
  JavaScript.invoke source (output body) decls 0 [.big 5]
example : evalTS "x ^ 7n & 3n" 5 = some (.ok (.big 6)) := by rfl'
example : replay "x ^ 7n & 3n" = some (.ok (.big 6)) := by rfl'
example : replay "(x ^ 7n) & 3n" = some (.ok (.big 2)) := by rfl'
example : replay "x | 7n & 3n" = some (.ok (.big 7)) := by rfl'

end BitwiseTests
