import EcmaArraySparseRead

namespace ECMA.Arrays.Sparse.Tests
open Source
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

local macro "proveSparse" : tactic =>
  `(tactic| (
    apply ECMA.Arrays.Sparse.verify
    · rfl'
    · intro length key old value bound
      cases key <;> simp [Source.letters, Numeral.digit, Option.guard,
        ECMA.Arrays.Sparse.File.symbolic, ECMA.Arrays.Sparse.initial,
        ECMA.Arrays.Sparse.observe, ECMA.Arrays.Sparse.Edit.observe,
        ECMA.Arrays.Sparse.Test.eval, ECMA.Arrays.Sparse.Expected.eval,
        ECMA.Arrays.Sparse.Input.eval, ECMA.Arrays.Sparse.Size.eval,
        ECMA.Arrays.Sparse.Key.before, ECMA.Arrays.Sparse.Key.bound,
        ECMA.Arrays.Sparse.maxLength, ECMA.Arrays.Sparse.Observation.has,
        ECMA.Arrays.Sparse.Observation.get, ECMA.Arrays.Sparse.Contract.eval] <;> grind))

private def sparseWriteTS := letters "export function patch(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out[4] = value;
    delete out[1];
    return out;
}

function patch_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === (xs.length < 5 ? 5 : xs.length) &&
        Object.hasOwn(result, i) === (i === 4 || (i !== 1 && Object.hasOwn(xs, i))) &&
        result[i] === (i === 4 ? value : i === 1 ? undefined : xs[i]);
}
"
private def sparseWriteJS := letters "export function patch(xs, value, i) {
    const out = [...xs];
    out[4] = value;
    delete out[1];
    return out;
}
function patch_ensures(xs, value, i, result) {
    return result.length === (xs.length < 5 ? 5 : xs.length) &&
        Object.hasOwn(result, i) === (i === 4 || (i !== 1 && Object.hasOwn(xs, i))) &&
        result[i] === (i === 4 ? value : i === 1 ? undefined : xs[i]);
}
"

private def sparseResizeTS := letters "export function shrinkGrow(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out.length = 2;
    out.length = 6;
    out[4] = undefined;
    return out;
}

function shrinkGrow_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === 6 &&
        Object.hasOwn(result, i) === (i === 4 || (Object.hasOwn(xs, i) && i < 2)) &&
        result[i] === (Object.hasOwn(xs, i) && i < 2 ? xs[i] : undefined);
}
"
private def sparseResizeJS := letters "export function shrinkGrow(xs, value, i) {
    const out = [...xs];
    out.length = 2;
    out.length = 6;
    out[4] = undefined;
    return out;
}
function shrinkGrow_ensures(xs, value, i, result) {
    return result.length === 6 &&
        Object.hasOwn(result, i) === (i === 4 || (Object.hasOwn(xs, i) && i < 2)) &&
        result[i] === (Object.hasOwn(xs, i) && i < 2 ? xs[i] : undefined);
}
"

private def sparseDeleteTS := letters "export function remove(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out[1] = value;
    delete out[1];
    return out;
}

function remove_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === (xs.length < 2 ? 2 : xs.length) &&
        Object.hasOwn(result, i) === (i !== 1 && Object.hasOwn(xs, i)) &&
        result[i] === (i === 1 ? undefined : xs[i]);
}
"
private def sparseDeleteJS := letters "export function remove(xs, value, i) {
    const out = [...xs];
    out[1] = value;
    delete out[1];
    return out;
}
function remove_ensures(xs, value, i, result) {
    return result.length === (xs.length < 2 ? 2 : xs.length) &&
        Object.hasOwn(result, i) === (i !== 1 && Object.hasOwn(xs, i)) &&
        result[i] === (i === 1 ? undefined : xs[i]);
}
"

private def sparseBoundaryTS := letters "export function boundary(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out[4294967295] = value;
    out.length = 0;
    return out;
}

function boundary_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === 0 &&
        Object.hasOwn(result, i) === (i === 4294967295) &&
        result[i] === (i === 4294967295 ? value : undefined);
}
"
private def sparseBoundaryJS := letters "export function boundary(xs, value, i) {
    const out = [...xs];
    out[4294967295] = value;
    out.length = 0;
    return out;
}
function boundary_ensures(xs, value, i, result) {
    return result.length === 0 &&
        Object.hasOwn(result, i) === (i === 4294967295) &&
        result[i] === (i === 4294967295 ? value : undefined);
}
"

private def sparseFaultTS := letters "export function missing(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out.length = 0;
    out[3] = undefined;
    return out;
}

function missing_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === 4 &&
        Object.hasOwn(result, i) === false &&
        result[i] === undefined;
}
"
private def sparseFaultJS := letters "export function missing(xs, value, i) {
    const out = [...xs];
    out.length = 0;
    out[3] = undefined;
    return out;
}
function missing_ensures(xs, value, i, result) {
    return result.length === 4 &&
        Object.hasOwn(result, i) === false &&
        result[i] === undefined;
}
"

private def sparseLengthFaultTS := letters "export function deleteLength(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out[1] = value;
    delete out[1];
    return out;
}

function deleteLength_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === xs.length &&
        Object.hasOwn(result, i) === (i !== 1 && Object.hasOwn(xs, i)) &&
        result[i] === (i === 1 ? undefined : xs[i]);
}
"
private def sparseLengthFaultJS := letters "export function deleteLength(xs, value, i) {
    const out = [...xs];
    out[1] = value;
    delete out[1];
    return out;
}
function deleteLength_ensures(xs, value, i, result) {
    return result.length === xs.length &&
        Object.hasOwn(result, i) === (i !== 1 && Object.hasOwn(xs, i)) &&
        result[i] === (i === 1 ? undefined : xs[i]);
}
"

set_option linter.unusedSimpArgs false in
private theorem sparseWrite_ok : ProgramCorrect sparseWriteTS sparseWriteJS := by
  proveSparse

set_option linter.unusedSimpArgs false in
private theorem sparseResize_ok : ProgramCorrect sparseResizeTS sparseResizeJS := by
  proveSparse

set_option linter.unusedSimpArgs false in
private theorem sparseDelete_ok : ProgramCorrect sparseDeleteTS sparseDeleteJS := by
  proveSparse

set_option linter.unusedSimpArgs false in
private theorem sparseBoundary_ok : ProgramCorrect sparseBoundaryTS sparseBoundaryJS := by
  proveSparse

example : ¬ ProgramCorrect sparseFaultTS sparseFaultJS :=
  failed_at [] 0 (.fromBig 3) (by rfl')
example : ¬ ProgramCorrect sparseLengthFaultTS sparseLengthFaultJS :=
  failed_at [] 7 .negZero (by rfl')

private def js (body spec : String) : List Nat := letters
  ("export function f(xs,v,i) { const a = [...xs]; " ++ body ++
   "; return a; } function f_ensures(xs,v,i,r) { return " ++ spec ++ "; }")

private def identitySpec :=
  "r.length === xs.length && Object.hasOwn(r, i) === Object.hasOwn(xs, i) && r[i] === xs[i]"

example : (readJS (js "a[0]=v; a[2]=undefined; delete a[1]; a.length=3" identitySpec)).isSome :=
  by decide +kernel

example : ["a[i]=v", "a[0]=i", "a[0]=xs[i]", "a.length=i", "a[1]=a[2]", "a[1]++",
    "a.length=-1", "a.length=4294967296", "a.length=1.5", "a[01]=v", "a[-1]=undefined",
    "a[0]=f(v)", "xs[0]=v", "delete xs[0]", "delete a.length", "a.length=v",
    "a[2]=v; return xs", "a[1]=0", "a[0]=v; a=xs", "a[1]=v; a.push(v)"].all
      (fun cmd => (readJS (js cmd identitySpec)).isNone) := by decide +kernel

example : ["r.length===0", "r.length===0 && r[i]===undefined",
    "r.length===0 && Object.hasOwn(r,i)===false && r[0]===undefined",
    "r.length===0 && Object.hasOwn(xs,i)===false && r[i]===undefined",
    "r.length===0 && Object.hasOwn(r,i)===false && r[i]===r[i]",
    "r.length===0 && Object.hasOwn(r,i)===false && r[i]===xs[0]",
    "r.length===0 && Object.hasOwn(r,i)===false && r[i]==undefined"].all
      (fun spec => (readJS (js "a.length=0" spec)).isNone) := by decide +kernel

example : readJS (letters "export function f(xs,Object,i) {
    const a=[...xs]; a[0]=Object; return a;
} function f_ensures(xs,Object,i,r) {
    return r.length===0 && Object.hasOwn(r,i)===false && r[i]===undefined;
}") = none := by decide +kernel

example : readJS (letters "export function f(xs,v,i) {
    const a=[. . .xs]; a[0]=v; return a;
} function f_ensures(xs,v,i,r) {
    return r.length===0 && Object.hasOwn(r,i)===false && r[i]===undefined;
}") = none := by decide +kernel

example : readPair sparseFaultTS (letters "export function missing(xs,value,i) {
    const out=[...xs]; out.length=0; out.length=4; return out;
} function missing_ensures(xs,value,i,result) {
    return result.length===4 && Object.hasOwn(result,i)===false && result[i]===undefined;
}") = none := by decide +kernel

end ECMA.Arrays.Sparse.Tests
