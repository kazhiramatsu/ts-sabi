import EcmaStringLaws
import EcmaScope
import EcmaValidity

/- Tests start at the JavaScript reader and use both evaluation paths.
   Every input and expected result below is ordinary UTF-16 or an exact
   primitive value. No host string or floating-point API runs the method. -/
namespace ECMA.StringTests
open Source Primitive

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 4096

private def source (body : String) : Program :=
  (read (letters ("export function f(x) { return " ++ body ++ "; }"))).getD []

private def agree (body : String) (c : Completion) (vs : List Value := []) : Prop :=
  let p := source body
  invoke p 128 [] (letters "f") vs = .done c ∧
    ((findProc p [] (letters "f")).bind fun f => Eval.eval p 2 f vs) = some c

-- Method call order includes all arguments, even the unused ones.
example : agree "null.charAt(1n / 0n)" (.error .typeError) := by constructor <;> rfl'
example : agree "(undefined.at)(1n / 0n)" (.error .typeError) := by constructor <;> rfl'
example : agree "(1n / 0n).slice(1n + 1)" (.error .rangeError) := by constructor <;> rfl'
example : agree "(1).charAt(1n / 0n)" (.error .rangeError) := by constructor <;> rfl'
example : agree "true.includes(1n)" (.error .typeError) := by constructor <;> rfl'
example : agree "'a'.charAt(1n, 1n / 0n)" (.error .rangeError) := by constructor <;> rfl'
example : agree "'a'.charAt(1n)" (.error .typeError) := by constructor <;> rfl'
example : agree "'a'.endsWith(x, 1n / 0n)" (.error .rangeError) [.sym 1] := by
  constructor <;> rfl'
example : agree "'a'.concat('b', x)" (.error .typeError) [.sym 1] := by constructor <;> rfl'

-- Computed access evaluates the index before GetValue.
example : agree "null[1n / 0n]" (.error .rangeError) := by constructor <;> rfl'
example : agree "undefined[0]" (.error .typeError) := by constructor <;> rfl'
example : agree "'😀'[-0]" (.ok (.str [0xd83d])) := by constructor <;> rfl'
example : agree "'😀'[1n]" (.ok (.str [0xde00])) := by constructor <;> rfl'
example : agree "'ab'[-1]" (.ok .undef) := by constructor <;> rfl'
example : agree "'ab'[1.5]" (.ok .undef) := by constructor <;> rfl'

-- at is relative, charAt absolute. Both preserve lone surrogate units.
example : agree "'😀'.at(-1)" (.ok (.str [0xde00])) := by constructor <;> rfl'
example : agree "'😀'.at(Infinity)" (.ok .undef) := by constructor <;> rfl'
example : agree "'😀'.charAt(-1)" (.ok (.str [])) := by constructor <;> rfl'
example : agree "('😀'.charAt)(-0.75)" (.ok (.str [0xd83d])) := by constructor <;> rfl'
example : agree "'😀'.charCodeAt(1.75)" (.ok (.num (.fromBig 0xde00))) := by constructor <;> rfl'
example : agree "''.charCodeAt()" (.ok (.num .nan)) := by constructor <;> rfl'
example : agree "'😀'.codePointAt(NaN)" (.ok (.num (.fromBig 0x1f600))) := by constructor <;> rfl'
example : agree "'😀'.codePointAt(1)" (.ok (.num (.fromBig 0xde00))) := by constructor <;> rfl'
example : agree "'\\uD800'.codePointAt()" (.ok (.num (.fromBig 0xd800))) := by
  constructor <;> rfl'
example : agree "'😀'.charAt(0).codePointAt(0)" (.ok (.num (.fromBig 0xd83d))) := by
  constructor <;> rfl'
example : agree "'😀'.codePointAt(-Infinity)" (.ok .undef) := by constructor <;> rfl'

-- Empty patterns, overlapping occurrences, and default positions.
example : agree "'😀'.includes('\\uDE00', 1)" (.ok (.bool true)) := by constructor <;> rfl'
example : agree "'undefined'.includes()" (.ok (.bool true)) := by constructor <;> rfl'
example : agree "'ab'.startsWith('b', 1.9)" (.ok (.bool true)) := by constructor <;> rfl'
example : agree "'ab'.endsWith('b', NaN)" (.ok (.bool false)) := by constructor <;> rfl'
example : agree "'ab'.endsWith('b', undefined)" (.ok (.bool true)) := by constructor <;> rfl'
example : agree "'a'.indexOf('', Infinity)" (.ok (.num (.fromBig 1))) := by constructor <;> rfl'
example : agree "'aaa'.indexOf('aa', NaN)" (.ok (.num (.ord 0))) := by constructor <;> rfl'
example : agree "'aaa'.lastIndexOf('aa', NaN)" (.ok (.num (.fromBig 1))) := by
  constructor <;> rfl'
example : agree "'aaa'.lastIndexOf('aa', -0)" (.ok (.num (.ord 0))) := by constructor <;> rfl'

example : agree "'ab'.slice(-1, undefined)" (.ok (.str [98])) := by constructor <;> rfl'
example : agree "'ab'.substring(1, -1)" (.ok (.str [97])) := by constructor <;> rfl'
example : agree "'\\ud800'.concat('\\udc00').codePointAt()" (.ok (.num (.fromBig 65536))) := by
  constructor <;> rfl'
example : agree "''.concat(-0, -1n, false, null) === '0-1falsenull'" (.ok (.bool true)) := by
  constructor <;> rfl'

-- Unsupported conversions do not prove either a result or an exception.
example : invoke (source "'ab'.slice('1')") 128 [] (letters "f") [] = .unsupported := by rfl'
example : invoke (source "'ab'.concat(0.1)") 128 [] (letters "f") [] = .unsupported := by rfl'
example : invoke (source "'a'[x]") 128 [] (letters "f") [.str [48]] = .unsupported := by rfl'
example : ["x.charAt", "x['charAt'](0)", "x['length']", "x.toLowerCase()", "x.charAt.call(x, 0)",
    "x.at(missing())", "missing().charAt(0)"].all (fun js => (source js).isEmpty) := by
  decide +kernel

-- Native values may only be used in their direct call positions. The
-- reader never manufactures a first-class function, even if the receiver
-- is nullish or an unsupported property sits in an unreachable branch.
example : [
    "Math", "Math.sign", "Number", "Number.isInteger", "Boolean", "BigInt",
    "Object.is", "null.charAt", "undefined.indexOf", "x.at.length",
    "(x.charAt || x.at)(0)", "(true ? x.charAt : x.at)(0)", "x?.unknown(0)",
    "x.charAt?.call(x, 0)", "(0, x.charAt)(0)", "x[('slice')](0)", "x[x](0)",
    "x.slice.bind(x)", "x.charAt.call(null, 1n / 0n)", "true || null.charAt",
    "Boolean(x.charAt)", "x.concat(Math.abs)", "x.includes(Boolean)"
  ].all (fun js => (source js).isEmpty) := by decide +kernel
example : [
    "const f = x.charAt; return f(0);",
    "const g = Math.max; return g(0);",
    "const Number = x; return Number.isNaN(x);",
    "return x.charAt(0); const x = 'a';"
  ].all (fun js => (read (letters ("function f(x){" ++ js ++ "}"))).isNone) := by decide +kernel

-- A receiver can itself be a user call, as can the index. Both must
-- participate in scoping, literal validation and recursion bounds.
private def nested : Program := (read (letters
  "function g(x){return x;} export function f(x){return g(x).at(g(-1));}")).getD []
example : Closed nested := by decide +kernel
example : Scoped nested := by decide +kernel
example : LiteralsValid nested := by decide +kernel
example : Bounded nested := by decide +kernel
example : invoke nested 128 [] (letters "f") [.str [65, 66]] = .done (.ok (.str [66])) := by rfl'
example : ¬ Bounded (source "f(x).charAt(0)") := by decide +kernel
example : ¬ Bounded (source "x.at(f(x))") := by decide +kernel

end ECMA.StringTests
