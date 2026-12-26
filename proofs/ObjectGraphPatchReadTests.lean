import ObjectGraphRead

namespace ECMA.Objects.Graph.PatchReadTests
open Source

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

private def tsPatch := letters "export function insertRows(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    const copy = rows.toSpliced(1, 1, rows[0], { n: x + 1n });
    copy[1].n += copy[2].n;
    copy[3] = copy[0];
    return copy[0] === rows[0] ? rows[0].n + rows[1].n + rows[2].n : 0n;
}

function insertRows_ensures(x: bigint, result: bigint): boolean {
    return result === 7n * x + 1n;
}
"
private def jsPatch := letters "export function insertRows(x) {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    const copy = rows.toSpliced(1, 1, rows[0], { n: x + 1n });
    copy[1].n += copy[2].n;
    copy[3] = copy[0];
    return copy[0] === rows[0] ? rows[0].n + rows[1].n + rows[2].n : 0n;
}
function insertRows_ensures(x, result) {
    return result === 7n * x + 1n;
}
"

private def tsPatchMutating := letters "export function exchange(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    const middle = rows[1];
    const removed = rows.splice(-2, 2, rows[2], rows[0]);
    removed[0].n += rows[1].n;
    removed[1].n += rows[2].n;
    return removed[0] === middle ? middle.n + rows[1].n + rows[2].n : 0n;
}

function exchange_ensures(x: bigint, result: bigint): boolean {
    return result === 10n * x;
}
"
private def jsPatchMutating := letters "export function exchange(x) {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    const middle = rows[1];
    const removed = rows.splice(-2, 2, rows[2], rows[0]);
    removed[0].n += rows[1].n;
    removed[1].n += rows[2].n;
    return removed[0] === middle ? middle.n + rows[1].n + rows[2].n : 0n;
}
function exchange_ensures(x, result) {
    return result === 10n * x;
}
"

private def tsPatchChain := letters "export function replaceTail(x: bigint): bigint {
    const values = [x, 2n * x, 3n * x];
    const out = values.reverse().splice(1, 9, values[2], values[1]).toSpliced(-1, 0, x + 1n).toReversed();
    return out[0] + out[1] + out[2] + values[0] + values[1];
}

function replaceTail_ensures(x: bigint, result: bigint): boolean {
    return result === 8n * x + 1n;
}
"
private def jsPatchChain := letters "export function replaceTail(x) {
    const values = [x, 2n * x, 3n * x];
    const out = values.reverse().splice(1, 9, values[2], values[1]).toSpliced(-1, 0, x + 1n).toReversed();
    return out[0] + out[1] + out[2] + values[0] + values[1];
}
function replaceTail_ensures(x, result) {
    return result === 8n * x + 1n;
}
"

private def tsPatchFault := letters "export function retain(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    const copy = rows.toSpliced(1);
    copy[0].n += x;
    return rows[0].n;
}

function retain_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
"
private def jsPatchFault := letters "export function retain(x) {
    const rows = [{ n: x }, { n: 2n * x }];
    const copy = rows.toSpliced(1);
    copy[0].n += x;
    return rows[0].n;
}
function retain_ensures(x, result) {
    return result === x;
}
"

example : ProgramCorrect tsPatch jsPatch := program_iff.mp (by rfl')
example : ProgramCorrect tsPatchMutating jsPatchMutating := program_iff.mp (by rfl')
example : ProgramCorrect tsPatchChain jsPatchChain := program_iff.mp (by rfl')

private def bad := (readTS tsPatchFault).get (by rfl')
private theorem wrong : Corresponds tsPatchFault jsPatchFault bad :=
  readPair_iff.mp (by rfl')
example : Counterexample tsPatchFault jsPatchFault bad ⟨1,2⟩ := wrong.exposes (by rfl')
example : ¬ProgramCorrect tsPatchFault jsPatchFault := wrong.refuted (o := ⟨1,2⟩) (by rfl')

-- Length writes follow removed-element writes, then insertion, even
-- when the receiver's length is unchanged. Zero arguments is legal JS.
private def one : ArrayOps.Patch :=
  ⟨true, .replace ⟨0, by decide⟩ ⟨1, by decide⟩, [.path (.root 5)]⟩
private def cells : List (Cell Locals.Expr) :=
  [array [.ref 4], ArrayOps.reserve 1, record [], record []]
set_option exponentiation.threshold 2048 in
example : ((one.exec 0 empty 2 3 1 (allocate cells 0)).map (·.events)) = some [
    .define 3 (.index 0) (.ref 4), .define 3 Dense.lengthKey (ArrayOps.lengthValue 1),
    .define 2 (.index 0) (.ref 5), .define 2 Dense.lengthKey (ArrayOps.lengthValue 1)] := by rfl'

private def compact (code : String) :=
  letters ("export function f(x){const a={rows:[{n:x},{n:2n*x}]};" ++ code ++
    "return a.rows[0].n;}function f_ensures(x,result){return result===2n*x;}")

example : [
    "a.rows.splice(0,1,a.rows[1]);", "a.rows.splice(-2,2,a.rows[1],a.rows[0]);",
    "a.rows.splice(-4294967295,4294967295,a.rows[1],a.rows[0]);",
    "a.rows.splice();a.rows[0].n+=x;", "a.rows.splice(2);a.rows[0].n+=x;",
    "a.rows.splice(1,-1);a.rows[0].n+=x;",
    "const b=a.rows.toSpliced();b[0].n+=x;",
    "const b=a.rows.toSpliced(1);b[0].n+=x;",
    "const b=a.rows.toSpliced(-9,1,a.rows[0]);b[0].n+=x;",
    "const b=a.rows.toSpliced(-1,0,{n:x});b[0].n+=b[1].n;",
    "const b=a.rows.toSpliced(1,-1);b[0].n+=x;",
    "const b=a.rows.toSpliced(0);b.reverse();a.rows[0].n+=x;"
  ].all (fun code => (readJS (compact code)).any File.verify) = true := by decide +kernel

-- Length-changing splice, unbounded offsets, missing fields, sparse
-- arrays and invalid method receivers are outside the fixed layout.
example : [
    "a.splice();", "a.rows[0].toSpliced();", "a.rows.splice(1);",
    "a.rows.splice(0,0,a.rows[0]);", "a.rows.splice(1,9,a.rows[0],a.rows[1]);",
    "a.rows.toSpliced(x,1);", "a.rows.toSpliced(1,0n);", "a.rows.splice(1.5,1,x);",
    "a.rows.toSpliced(01,0);", "a.rows.toSpliced(4294967296,1);",
    "a.rows.toSpliced(1,2,missing);", "a.rows.splice(1,1,a.rows[2]);",
    "a.rows.toSpliced(0,,x);", "a.rows.toSpliced(1,1,[,a.rows]);",
    "const b=a.rows.splice(0,0);b[0]=a;", "const b=a.rows.toSpliced(1);b[1]=a;"
  ].all (fun code => (readJS (compact code)).isNone) = true := by decide +kernel

private def changed := letters "export function retain(x) {
    const rows = [{ n: x }, { n: 2n * x }];
    const copy = rows.toSpliced(0, 1, { n: x });
    copy[0].n += x;
    return rows[0].n;
}
function retain_ensures(x, result) {
    return result === x;
}
"
example : (readJS changed).any File.verify = true := by rfl'
example : readPair tsPatchFault changed = none := by decide +kernel

end ECMA.Objects.Graph.PatchReadTests
