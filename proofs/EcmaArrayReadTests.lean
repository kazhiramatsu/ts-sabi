import EcmaArrayRead

namespace ECMA.Arrays.Tests
open Primitive Source
set_option maxRecDepth 20000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

private def mixed : Dense := [.big 3, .str [0xd800], .bool false, .undef, .num .negZero]

example : property? mixed .negZero = some (.big 3) := by rfl'
example : property? mixed (.fromBig 3) = some .undef := by rfl'
example : property? mixed (.fromBig 5) = none := by rfl'
example : property? mixed .nan = none := by rfl'
example : relative? mixed .nan = some (.big 3) := by rfl'
example : property? mixed (.ord 0x3ff8000000000000) = none := by rfl'
example : relative? mixed (.ord 0x3ff8000000000000) = some (.str [0xd800]) := by rfl'
example : relative? mixed (.ord (-0x3ff8000000000000)) = some (.num .negZero) := by rfl'
example : relative? mixed (.ord 0x7ff0000000000000) = none := by rfl'
example : relative? mixed (.ord (-0x7ff0000000000000)) = none := by rfl'
example : relative? mixed (.fromBig (-5)) = some (.big 3) := by rfl'
example : relative? mixed (.fromBig (-6)) = none := by rfl'
example (xs : Dense) : own xs 4294967295 = none := by rfl

example : observe (typedAt .num [.negZero, .nan] (.fromBig 1)) = some (.ok (.num .nan)) :=
  by rfl'
example : observe (typedIndex .str [[0xd800]] .nan) = some (.error .bounds) := by rfl'
example : observe (typedAt .str [[0xd800]] .nan) = some (.ok (.str [0xd800])) := by rfl'
example : observe (typedIndex .bool [false] .negZero) = some (.ok (.bool false)) := by rfl'
example : observe (typedIndex .big [7] (.fromBig (-1))) = some (.error .bounds) := by rfl'
example : observe (typedAt .big [7] (.fromBig (-1))) = some (.ok (.big 7)) := by rfl'

-- Fixtures paired with the actual tsc-rs ESNext output.
private def arrayReadTS := letters "export function lookup(xs: readonly bigint[], i: number): bigint | undefined {
    if (Number.isInteger(i) && i >= 0 && i < xs.length) return xs[i];
    return undefined;
}

function lookup_ensures(xs: readonly bigint[], i: number, result: bigint | undefined): boolean {
    return Number.isInteger(i) && i >= 0 && i < xs.length
        ? result === xs.at(i)
        : result === undefined;
}
"
private def arrayReadJS := letters "export function lookup(xs, i) {
    if (Number.isInteger(i) && i >= 0 && i < xs.length)
        return xs[i];
    return undefined;
}
function lookup_ensures(xs, i, result) {
    return Number.isInteger(i) && i >= 0 && i < xs.length
        ? result === xs.at(i)
        : result === undefined;
}
"

example : ProgramCorrect arrayReadTS arrayReadJS := by
  apply program_iff.mp
  decide +kernel

private def arrayLastTS := letters "export function last(xs: readonly bigint[]): bigint | undefined {
    return xs.at(-1);
}

function last_ensures(xs: readonly bigint[], result: bigint | undefined): boolean {
    return xs.length === 0 ? result === undefined : result === xs[xs.length - 1];
}
"
private def arrayLastJS := letters "export function last(xs) {
    return xs.at(-1);
}
function last_ensures(xs, result) {
    return xs.length === 0 ? result === undefined : result === xs[xs.length - 1];
}
"

example : ProgramCorrect arrayLastTS arrayLastJS := by
  apply program_iff.mp
  decide +kernel

private def arrayLengthTS := letters "export function count(xs: readonly bigint[]): number {
    return xs.length;
}

function count_ensures(values: readonly bigint[], result: number): boolean {
    return result === values.length;
}
"
private def arrayLengthJS := letters "export function count(xs) {
    return xs.length;
}
function count_ensures(values, result) {
    return result === values.length;
}
"

example : ProgramCorrect arrayLengthTS arrayLengthJS := by
  apply program_iff.mp
  decide +kernel

private def arrayReadFaultTS := letters "export function relative(xs: readonly bigint[], i: number): bigint | undefined {
    return xs.at(i);
}

function relative_ensures(xs: readonly bigint[], i: number, result: bigint | undefined): boolean {
    return result === (Number.isInteger(i) && i >= 0 && i < xs.length ? xs[i] : undefined);
}
"
private def arrayReadFaultJS := letters "export function relative(xs, i) {
    return xs.at(i);
}
function relative_ensures(xs, i, result) {
    return result === (Number.isInteger(i) && i >= 0 && i < xs.length ? xs[i] : undefined);
}
"

private theorem arrayReadFault_evidence :
    (readPair arrayReadFaultTS arrayReadFaultJS).bind File.witness =
      some ⟨[0, 1, 2], -2, .big 1, .mismatch⟩ := by rfl'

example : ¬ ProgramCorrect arrayReadFaultTS arrayReadFaultJS :=
  (counterexample arrayReadFault_evidence).1

private def arrayBoundsFaultTS := letters "export function head(xs: readonly bigint[]): bigint | undefined {
    return xs[0];
}

function head_ensures(xs: readonly bigint[], result: bigint | undefined): boolean {
    return result === xs.at(0);
}
"
private def arrayBoundsFaultJS := letters "export function head(xs) {
    return xs[0];
}
function head_ensures(xs, result) {
    return result === xs.at(0);
}
"

private theorem arrayBoundsFault_evidence :
    (readPair arrayBoundsFaultTS arrayBoundsFaultJS).bind File.witness =
      some ⟨[], 0, .undef, .implementation⟩ := by rfl'

example : ¬ ProgramCorrect arrayBoundsFaultTS arrayBoundsFaultJS :=
  (counterexample arrayBoundsFault_evidence).1

private def arraySpecFaultTS := letters "export function first(xs: readonly bigint[]): bigint | undefined {
    return xs.at(0);
}

function first_ensures(xs: readonly bigint[], result: bigint | undefined): boolean {
    return result === xs[0];
}
"
private def arraySpecFaultJS := letters "export function first(xs) {
    return xs.at(0);
}
function first_ensures(xs, result) {
    return result === xs[0];
}
"

private theorem arraySpecFault_evidence :
    (readPair arraySpecFaultTS arraySpecFaultJS).bind File.witness =
      some ⟨[], 0, .undef, .specification⟩ := by rfl'

example : ¬ ProgramCorrect arraySpecFaultTS arraySpecFaultJS :=
  (counterexample arraySpecFault_evidence).1

-- Keep all identifiers, arity, operators and argument guards observable.
example : readPair arrayReadTS (letters "export function lookup(xs, i) {
  return xs.at(i);
}
function lookup_ensures(xs, i, result) {
  return Number.isInteger(i) && i >= 0 && i < xs.length
    ? result === xs.at(i) : result === undefined;
}") = none := by decide +kernel

private def program (body : String) : List Nat := letters
  ("export function f(xs, i) {" ++ body ++
    "} function f_ensures(xs, i, result) { return result === xs.at(i); }")

example : ["return xs[-1];", "return xs.at();", "return xs.at(i, 1);",
    "return xs.slice(0);", "return xs.at(i + 1);", "return xs.at?.(i);",
    "return xs.pop();", "return xs[true];", "return xs['0'];", "return xs[i] = 1;",
    "return\nxs.at(i);", "return/*\n*/xs.at(i);", "return xs.at(i); xs[0]++;",
    "return i > = 0 ? xs[i] : undefined;",
    "return Number.isInteger(i) && i > /* gap */ = 0 && i < xs.length ? xs[i] : undefined;",
    "if (i >= 0 && i < xs.length) return xs[i]; return undefined;"].all
    (fun body => (readJS (program body)).isNone) := by decide +kernel

example : readJS (letters "export function f(xs, Number) { return xs.at(Number); }
  function f_ensures(xs, i, y) { return y === xs.at(i); }") = none := by decide +kernel
example : readJS (letters "export function f(xs, i) { return xs.at(i); }
  function f_ensures(xs, i, xs) { return xs === xs.at(i); }") = none := by decide +kernel
example : readTS (letters "export function f(xs: bigint[]): bigint | undefined {
  return xs.at(0); }
  function f_ensures(xs: readonly bigint[], r: bigint | undefined): boolean {
    return r === xs.at(0); }") = none := by decide +kernel

end ECMA.Arrays.Tests
