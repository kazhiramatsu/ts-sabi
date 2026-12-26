import ScalarOptionalRuntime
import JavaScript
import SourceCalls

namespace ScalarOptionalTests
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
open Source Scalar Primitive

private def typed (expr : String) := letters
  ("export function read(s: string | null, i: number): string | undefined { return " ++
   expr ++ "; }")
private def emitted (expr : String) := letters
  ("export function read(s, i) { return " ++ expr ++ "; }")
private def ts := typed "s?.[i]"
private def js := emitted "s?.[i]"
private def decls := (declarationsOf ts).getD []
private def functions := (Scalar.library ts decls).getD []

example : JavaScript.Agrees ts js decls :=
  ⟨by decide +kernel, by decide +kernel,
    ⟨functions, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

example : JavaScript.library ts (emitted "s[i]") decls ≠ some functions := by decide +kernel
example : JavaScript.library ts (emitted "s?.at(i)") decls ≠ some functions := by decide +kernel

private def read (expr : String) (s : Value) (i : JSNumber := .ord 0) :=
  Scalar.invoke (typed expr) decls 0 [.union s, .num i]

private def size (expr : String) (s : Value) :=
  let text := letters ("function size(s: string | null): number | undefined { return " ++
    expr ++ "; }")
  Scalar.invoke text ((declarationsOf text).getD []) 0 [.union s]

example : read "s?.[i]" .null = some (.ok (.union .undef)) := by rfl'
example : read "s?.[i]" (.str []) = some (.ok (.union .undef)) := by rfl'
example : read "s?.[i]" (.str [0xd800,0xdc00]) .negZero =
    some (.ok (.union (.str [0xd800]))) := by rfl'
example : read "s?.[i]" (.str [0xd800,0xdc00]) (.fromBig 1) =
    some (.ok (.union (.str [0xdc00]))) := by rfl'
example : read "s?.[i]" (.str [65]) .nan = some (.ok (.union .undef)) := by rfl'
example : read "s?.[i]" (.str [65]) (.ord 0x3fe0000000000000) =
    some (.ok (.union .undef)) := by rfl'
example : read "s?.[i]" (.str [65]) (.fromBig (-1)) = some (.ok (.union .undef)) := by rfl'
example : read "s?.at?.(i)" (.str [65]) (.fromBig (-1)) =
    some (.ok (.union (.str [65]))) := by rfl'
example : read "s?.slice(1)[i]" (.str [65]) = some (.ok (.union .undef)) := by rfl'
example : read "s?.charAt(i)" (.str []) = some (.ok (.union (.str []))) := by rfl'
example : read "s?.at(i)?.charAt(0)" (.str []) = some (.ok (.union .undef)) := by rfl'
example : read "s?.charAt(i).concat('!')" (.str [65]) =
    some (.ok (.union (.str [65,33]))) := by rfl'
example : read "s?.charAt(i).concat('!')" .null = some (.ok (.union .undef)) := by rfl'
example : read "s?.[Number(1n/0n)]" .null = some (.ok (.union .undef)) := by rfl'
example : read "s?.[Number(1n/0n)]" (.str []) = some (.error .divisor) := by rfl'
example : read "s?.charAt(Number(1n/0n))" .null = some (.ok (.union .undef)) := by rfl'
example : read "s?.charAt(Number(1n/0n))" (.str []) = some (.error .divisor) := by rfl'
example : read "s?.at(9)?.charAt(Number(1n/0n))" (.str []) =
    some (.ok (.union .undef)) := by rfl'
example : read "s?.at(0)?.charAt(Number(1n/0n))" (.str [65]) = some (.error .divisor) := by rfl'
example : read "s?.at(s?.length ?? 0)" (.str [65]) = some (.ok (.union .undef)) := by rfl'

example : size "s?.slice(1).length" .null = some (.ok (.union .undef)) := by rfl'
example : size "(s?.slice(1))?.length" .null = some (.ok (.union .undef)) := by rfl'
example : size "(s?.slice(1)).length" .null = none := by rfl'
example : size "s?.at(1).length" (.str []) = none := by rfl'
example : size "s?.at(1)?.length" (.str []) = some (.ok (.union .undef)) := by rfl'
example : size "s?.length" (.str [65]) = some (.ok (.union (.num (.fromBig 1)))) := by rfl'

example : ["s ? .at(i)", "s ?/**/.[i]", "s?\n.charAt(i)", "s?.", "s?..charAt(i)",
    "s?.(i)", "(s?.at)(i)", "s?.[true]", "s?.unknown()", "s?.charAt", "s?.length?.()",
    "s?.at?.()", "s?.charAt(i)?.[false]"].all (fun x => (read x .null).isNone) :=
  by decide +kernel

-- A call inside a guarded key remains a dependency even on short-circuited paths.
example : declaredCalls (typed "s?.[read(s, i)]") decls = some [(0, 0)] := by decide +kernel


-- The proof of a short circuit has no premise about the key's execution.
-- A deliberately unbound key is therefore harmless.
example (p : ECMA.Program) (ρ : ECMA.Env) :
    Scalar.Optional.Runs p ρ id (optionalText (Term.ret .null) fun s =>
      Term.unary (Term.binary (Term.ret s) (Term.fail .bounds) unitAtIndex?) boxOptionalText)
      (ECMA.Optional.lower (.lit .null) [.short [0], .index (.var [1])]) := by
  refine Scalar.Optional.indexed_runs ?_ ⟨trivial, .step .literal .done⟩ rfl ?_
  · rintro v h
    change Except.ok Value.null = _ at h
    cases h
    exact Or.inl rfl
  · intro s h
    change Except.ok Value.null = _ at h
    cases h

-- When the receiver is present, the independent small-step semantics
-- evaluates every numeric key with the same hit or undefined result.
example (p : ECMA.Program) (ρ : ECMA.Env) (s : JSText.Units) (i : JSNumber) :
    Scalar.Optional.Runs p ρ id (optionalText (Term.ret (.str s)) fun x =>
      Term.unary (Term.binary (Term.ret x) (Term.ret i) unitAtIndex?) boxOptionalText)
      (ECMA.Optional.lower (.lit (.str s)) [.short [0], .index (.lit (.num i))]) := by
  refine Scalar.Optional.indexed_runs ?_ ⟨trivial, .step .literal .done⟩ rfl
    (fun _ _ => ⟨trivial, .step .literal .done⟩)
  rintro v h
  change Except.ok (Value.str s) = _ at h
  cases h
  exact Or.inr ⟨s, rfl⟩

end ScalarOptionalTests
