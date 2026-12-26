import EcmaOptionalLaws
import EcmaScope
import EcmaValidity

/- Source tests exercise both evaluators, including skips that suppress a
   throwing key or argument. Grouping the result ends a continuous chain. -/
namespace ECMA.OptionalTests
open Source Primitive

set_option maxRecDepth 15000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096

private def source (body : String) : Program :=
  (read (letters ("export function f(x) { return " ++ body ++ "; }"))).getD []

private def agree (body : String) (x : Value) (c : Completion) : Prop :=
  let p := source body
  invoke p 192 [] (letters "f") [x] = .done c ∧
    ((findProc p [] (letters "f")).bind fun f => Eval.eval p 2 f [x]) = some c

-- An optional base suppresses the entire continuous chain. Optional
-- invocation after a strict property read still checks the receiver.
example (x : Value) : agree "x?.charAt(1n / 0n)" x
    (if x.nullish then .ok .undef else .error .rangeError) := by
  cases x <;> constructor <;> rfl'

example (x : Value) : agree "x?.[1n / 0n]" x
    (if x.nullish then .ok .undef else .error .rangeError) := by
  cases x <;> constructor <;> rfl'

example (x : Value) : agree "x.at?.(1n / 0n)" x
    (if x.nullish then .error .typeError
      else if Optional.stringReceiver x then .error .rangeError else .ok .undef) := by
  cases x <;> constructor <;> rfl'

example (x : Value) : agree "x?.at?.(1n / 0n)" x
    (if Optional.stringReceiver x then .error .rangeError else .ok .undef) := by
  cases x <;> constructor <;> rfl'

example (s : JSText.Units) : agree "x?.at(0)?.length" (.str s)
    (if s.isEmpty then .ok .undef else .ok (.num (.fromBig 1))) := by
  cases s <;> constructor <;> rfl'

example (s : JSText.Units) : agree "x?.at(0).length" (.str s)
    (if s.isEmpty then .error .typeError else .ok (.num (.fromBig 1))) := by
  cases s <;> constructor <;> rfl'

example : agree "x?.at(1).length" .null (.ok .undef) := by constructor <;> rfl'
example : agree "(x?.at(1)).length" .null (.error .typeError) := by constructor <;> rfl'
example : agree "(x?.at(1))?.length" .null (.ok .undef) := by constructor <;> rfl'
example : agree "x?.at(9).includes(1n/0n)" (.str [65]) (.error .typeError) := by
  constructor <;> rfl'
example : agree "x?.at(9)?.includes(1n/0n)" (.str [65]) (.ok .undef) := by constructor <;> rfl'
example : agree "x?.length" (.bool false) (.ok .undef) := by constructor <;> rfl'
example : agree "x?.[0]?.at?.(0)?.length ?? 42" (.str [0xd800]) (.ok (.num (.fromBig 1))) := by
  constructor <;> rfl'
example : agree "(x.at)?.(0)" (.str [65]) (.ok (.str [65])) := by constructor <;> rfl'
example : agree "x?.at((1n, x?.length))" (.str [65]) (.ok .undef) := by constructor <;> rfl'
example : agree "x?.at(x?.at(0)?.length)?.charAt(0)" (.str [65,66]) (.ok (.str [66])) := by
  constructor <;> rfl'
example : agree "x?.\\u0063harAt(0)" (.str [65]) (.ok (.str [65])) := by constructor <;> rfl'
example : agree "x?. /* comment */ at(0)" (.str [65]) (.ok (.str [65])) := by constructor <;> rfl'
example : agree "x?.5 : 0" (.bool true) (.ok (.num (.ord 0x3fe0000000000000))) := by
  constructor <;> rfl'
example : agree "x ? .5 : 0" (.bool true) (.ok (.num (.ord 0x3fe0000000000000))) := by
  constructor <;> rfl'

-- No dynamic or detached calls. A question mark separated from the dot
-- by trivia cannot be an optional chaining punctuator.
example : ["(x?.at)(1n / 0n)", "(x?.at)?.(0)", "x?.at", "x?.unknown()",
    "x?.['length']", "x?.(1)", "x?.at(missing())", "x ? .at(0)", "x ?/**/.length",
    "x ?\n.[0]", "x?.", "x?..length", "x?.at?.(missing())"].all
    (fun body => (source body).isEmpty) := by decide +kernel

private def nested := source "x?.at(x?.at(0)?.length)?.[0]?.length ?? 0"
example : Closed nested := by decide +kernel
example : Scoped nested := by decide +kernel
example : Bounded nested := by decide +kernel
example : LiteralsValid nested := by decide +kernel
example : ¬ Bounded (source "x?.at(f(x))") := by decide +kernel
example : ¬ Bounded (source "x?.[f(x)]") := by decide +kernel
example : (Optional.compile (.lit .null) [.short [0,1], .index (.var [0,1])]).isNone := by
  decide +kernel
example : (Optional.compile (.lit .null)
    [.optionalCall [0,1] .textAt [.var [0,1]]]).isNone := by decide +kernel

end ECMA.OptionalTests
