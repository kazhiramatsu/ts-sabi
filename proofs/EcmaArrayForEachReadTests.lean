import EcmaArrayForEachRead

namespace ECMA.Arrays.Sparse.ForEach.Tests
open Source
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

local macro "proveForEach" : tactic =>
  `(tactic| (
    apply ECMA.Arrays.Sparse.ForEach.verify
    · rfl'
    · intro length key old value bound
      cases key <;> simp [Source.letters, Numeral.digit, Option.guard,
        ECMA.Arrays.Sparse.ForEach.File.symbolic, ECMA.Arrays.Sparse.initial,
        ECMA.Arrays.Sparse.ForEach.projected, ECMA.Arrays.Sparse.ForEach.applyEvents,
        ECMA.Arrays.Sparse.ForEach.update, ECMA.Arrays.Sparse.ForEach.View.at_if,
        ECMA.Arrays.Sparse.observe, ECMA.Arrays.Sparse.Edit.observe,
        ECMA.Arrays.Sparse.Test.eval, ECMA.Arrays.Sparse.Expected.eval,
        ECMA.Arrays.Sparse.Input.eval, ECMA.Arrays.Sparse.Size.eval,
        ECMA.Arrays.Sparse.Key.before, ECMA.Arrays.Sparse.Key.bound,
        ECMA.Arrays.Sparse.maxLength, ECMA.Arrays.Sparse.Observation.has,
        ECMA.Arrays.Sparse.Observation.get, ECMA.Arrays.Sparse.Contract.eval] <;> grind))

private def forEachFillTS := letters "export function fillFuture(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out[3] = value;
    delete out[2];
    out[1] = 7n;
    out.forEach((x, j) => {
        if (j === 1) {
            out[2] = value;
        }
        if (j === 2) {
            delete out[3];
        }
        if (j === 3) {
            out[4] = value;
        }
    });
    return out;
}

function fillFuture_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === (xs.length < 4 ? 4 : xs.length) &&
        Object.hasOwn(result, i) === (i === 1 || i === 2 || (i !== 3 && Object.hasOwn(xs, i))) &&
        result[i] === (i === 1 ? 7n : i === 2 ? value : i === 3 ? undefined : xs[i]);
}
"
private def forEachFillJS := letters "export function fillFuture(xs, value, i) {
    const out = [...xs];
    out[3] = value;
    delete out[2];
    out[1] = 7n;
    out.forEach((x, j) => {
        if (j === 1) {
            out[2] = value;
        }
        if (j === 2) {
            delete out[3];
        }
        if (j === 3) {
            out[4] = value;
        }
    });
    return out;
}
function fillFuture_ensures(xs, value, i, result) {
    return result.length === (xs.length < 4 ? 4 : xs.length) &&
        Object.hasOwn(result, i) === (i === 1 || i === 2 || (i !== 3 && Object.hasOwn(xs, i))) &&
        result[i] === (i === 1 ? 7n : i === 2 ? value : i === 3 ? undefined : xs[i]);
}
"

private def forEachSnapshotTS := letters "export function snapshot(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out.length = 2;
    out[0] = value;
    delete out[1];
    out.forEach((x, j) => {
        if (j === 0) {
            out[1] = undefined;
        }
        if (j === 1) {
            out[2] = value;
        }
        if (j === 2) {
            out[3] = 8n;
        }
    });
    return out;
}

function snapshot_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === 3 &&
        Object.hasOwn(result, i) === (i === 0 || i === 1 || i === 2) &&
        result[i] === (i === 0 || i === 2 ? value : undefined);
}
"
private def forEachSnapshotJS := letters "export function snapshot(xs, value, i) {
    const out = [...xs];
    out.length = 2;
    out[0] = value;
    delete out[1];
    out.forEach((x, j) => {
        if (j === 0) {
            out[1] = undefined;
        }
        if (j === 1) {
            out[2] = value;
        }
        if (j === 2) {
            out[3] = 8n;
        }
    });
    return out;
}
function snapshot_ensures(xs, value, i, result) {
    return result.length === 3 &&
        Object.hasOwn(result, i) === (i === 0 || i === 1 || i === 2) &&
        result[i] === (i === 0 || i === 2 ? value : undefined);
}
"

private def forEachShrinkTS := letters "export function stopEarly(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out[0] = value;
    out[2] = 5n;
    out.forEach((x, j) => {
        if (j === 0) {
            out.length = 1;
        }
        if (j === 2) {
            out[3] = 7n;
        }
    });
    return out;
}

function stopEarly_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === 1 &&
        Object.hasOwn(result, i) === (i === 0) &&
        result[i] === (i === 0 ? value : undefined);
}
"
private def forEachShrinkJS := letters "export function stopEarly(xs, value, i) {
    const out = [...xs];
    out[0] = value;
    out[2] = 5n;
    out.forEach((x, j) => {
        if (j === 0) {
            out.length = 1;
        }
        if (j === 2) {
            out[3] = 7n;
        }
    });
    return out;
}
function stopEarly_ensures(xs, value, i, result) {
    return result.length === 1 &&
        Object.hasOwn(result, i) === (i === 0) &&
        result[i] === (i === 0 ? value : undefined);
}
"

private def forEachEmptyTS := letters "export function emptySafe(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out.forEach((x, j) => {
        if (j === 0) {
            out[0] = value;
        }
    });
    return out;
}

function emptySafe_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === xs.length &&
        Object.hasOwn(result, i) === Object.hasOwn(xs, i) &&
        result[i] === (i === 0 && Object.hasOwn(xs, i) ? value : xs[i]);
}
"
private def forEachEmptyJS := letters "export function emptySafe(xs, value, i) {
    const out = [...xs];
    out.forEach((x, j) => {
        if (j === 0) {
            out[0] = value;
        }
    });
    return out;
}
function emptySafe_ensures(xs, value, i, result) {
    return result.length === xs.length &&
        Object.hasOwn(result, i) === Object.hasOwn(xs, i) &&
        result[i] === (i === 0 && Object.hasOwn(xs, i) ? value : xs[i]);
}
"

private def forEachFaultTS := letters "export function lateWrite(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out.length = 1;
    out[0] = value;
    out.forEach((x, j) => {
        if (j === 0) {
            out[1] = value;
        }
        if (j === 1) {
            out[2] = value;
        }
    });
    return out;
}

function lateWrite_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === 3 &&
        Object.hasOwn(result, i) === (i === 0 || i === 1 || i === 2) &&
        result[i] === (i === 0 || i === 1 || i === 2 ? value : undefined);
}
"
private def forEachFaultJS := letters "export function lateWrite(xs, value, i) {
    const out = [...xs];
    out.length = 1;
    out[0] = value;
    out.forEach((x, j) => {
        if (j === 0) {
            out[1] = value;
        }
        if (j === 1) {
            out[2] = value;
        }
    });
    return out;
}
function lateWrite_ensures(xs, value, i, result) {
    return result.length === 3 &&
        Object.hasOwn(result, i) === (i === 0 || i === 1 || i === 2) &&
        result[i] === (i === 0 || i === 1 || i === 2 ? value : undefined);
}
"

private def forEachHoleFaultTS := letters "export function skipHole(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out.length = 2;
    out[0] = value;
    out[1] = 2n;
    out.forEach((x, j) => {
        if (j === 0) {
            delete out[1];
        }
        if (j === 1) {
            out[0] = 0n;
        }
    });
    return out;
}

function skipHole_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === 2 &&
        Object.hasOwn(result, i) === (i === 0) &&
        result[i] === (i === 0 ? 0n : undefined);
}
"
private def forEachHoleFaultJS := letters "export function skipHole(xs, value, i) {
    const out = [...xs];
    out.length = 2;
    out[0] = value;
    out[1] = 2n;
    out.forEach((x, j) => {
        if (j === 0) {
            delete out[1];
        }
        if (j === 1) {
            out[0] = 0n;
        }
    });
    return out;
}
function skipHole_ensures(xs, value, i, result) {
    return result.length === 2 &&
        Object.hasOwn(result, i) === (i === 0) &&
        result[i] === (i === 0 ? 0n : undefined);
}
"

set_option linter.unusedSimpArgs false in
private theorem forEachFill_ok : ProgramCorrect forEachFillTS forEachFillJS := by
  proveForEach

set_option linter.unusedSimpArgs false in
private theorem forEachSnapshot_ok : ProgramCorrect forEachSnapshotTS forEachSnapshotJS := by
  proveForEach

set_option linter.unusedSimpArgs false in
private theorem forEachShrink_ok : ProgramCorrect forEachShrinkTS forEachShrinkJS := by
  proveForEach

set_option linter.unusedSimpArgs false in
private theorem forEachEmpty_ok : ProgramCorrect forEachEmptyTS forEachEmptyJS := by
  proveForEach

example : ¬ ProgramCorrect forEachFaultTS forEachFaultJS :=
  failed_at [] 1 (.fromBig 2) (by rfl')
example : ¬ ProgramCorrect forEachHoleFaultTS forEachHoleFaultJS :=
  failed_at [] 1 .negZero (by rfl')

private def script (callback : String) := letters
  ("export function f(xs,v,i) { const a = [...xs]; a.forEach(" ++ callback ++
    "); return a; } function f_ensures(xs,v,i,r) { return r.length===xs.length && " ++
    "Object.hasOwn(r,i)===Object.hasOwn(xs,i) && r[i]===xs[i]; }")

example : (readJS (script "(x,j)=>{if(j===0){a[1]=v;}if(j===1){delete a[2];}}")).isSome :=
  by decide +kernel

example : ["(x,j)=>{}", "(x,j)=>{a[1]=v;}", "(x,j)=>{if(i===0){a[1]=v;}}",
    "(x,j)=>{if(j==0){a[1]=v;}}", "(x,j)=>{if(j===0){a[j]=v;}}",
    "(x,j)=>{if(j===0){a[1]=x;}}", "(x,j)=>{if(j===0){a[1]=i;}}",
    "(x,j)=>{if(j===0){xs[1]=v;}}", "(x,j)=>{if(j===0){a.length=-1;}}",
    "(x,j)=>{if(j===0){return a;}}", "(x,j)=>{if(j===0){throw x;}}",
    "(x,j)=>{if(j===1){a[0]=v;}if(j===0){a[1]=v;}}",
    "(x,j)=>{if(j===0){a[1]=v;}if(j===0){a[2]=v;}}",
    "(x,j)=>{if(j===0){a[1]=v;}else{delete a[2];}}",
    "(x,j)\n=>{if(j===0){a[1]=v;}}", "(v,j)=>{if(j===0){a[1]=v;}}",
    "(x,i)=>{if(i===0){a[1]=v;}}", "(x,j)=>{if(j===0){a[1]=v;}},a"].all
    (fun callback => (readJS (script callback)).isNone) := by decide +kernel

example : readPair forEachEmptyTS (letters "export function emptySafe(xs,value,i) {
    const out=[...xs];
    out.forEach((x,j)=>{if(j===1){out[0]=value;}});
    return out;
} function emptySafe_ensures(xs,value,i,result) {
    return result.length===xs.length &&
      Object.hasOwn(result,i)===Object.hasOwn(xs,i) &&
      result[i]===(i===0 && Object.hasOwn(xs,i)?value:xs[i]);
}") = none := by decide +kernel

end ECMA.Arrays.Sparse.ForEach.Tests
