import ObjectGraphRead

namespace ECMA.Objects.Graph.ArrayCopyReadTests
open Source

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

private def tsArrayCopy := letters "export function view(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    const copy = rows.toReversed().slice(0, 2);
    copy[0].n += x;
    copy[1] = rows[0];
    return copy !== rows ? rows[2].n + rows[1].n : 0n;
}

function view_ensures(x: bigint, result: bigint): boolean {
    return result === 6n * x;
}
"
private def jsArrayCopy := letters "export function view(x) {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    const copy = rows.toReversed().slice(0, 2);
    copy[0].n += x;
    copy[1] = rows[0];
    return copy !== rows ? rows[2].n + rows[1].n : 0n;
}
function view_ensures(x, result) {
    return result === 6n * x;
}
"

private def tsArrayWith := letters "export function replaceLast(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    const copy = rows.with(-1, rows[0]);
    copy[1].n += x;
    return copy[0] === copy[1] ? rows[0].n + rows[1].n : 0n;
}

function replaceLast_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x;
}
"
private def jsArrayWith := letters "export function replaceLast(x) {
    const rows = [{ n: x }, { n: 2n * x }];
    const copy = rows.with(-1, rows[0]);
    copy[1].n += x;
    return copy[0] === copy[1] ? rows[0].n + rows[1].n : 0n;
}
function replaceLast_ensures(x, result) {
    return result === 4n * x;
}
"

private def tsArrayChain := letters "export function sequence(x: bigint): bigint {
    const values = [x, 2n * x, 3n * x, 4n * x];
    const current = values.reverse().slice(-3).copyWithin(1, 0, 2).with(-1, values[0]).reverse();
    return current[0] + current[1] + values[3];
}

function sequence_ensures(x: bigint, result: bigint): boolean {
    return result === 8n * x;
}
"
private def jsArrayChain := letters "export function sequence(x) {
    const values = [x, 2n * x, 3n * x, 4n * x];
    const current = values.reverse().slice(-3).copyWithin(1, 0, 2).with(-1, values[0]).reverse();
    return current[0] + current[1] + values[3];
}
function sequence_ensures(x, result) {
    return result === 8n * x;
}
"

private def tsArrayCopyFault := letters "export function shallow(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    const copy = rows.toReversed();
    copy[0].n += x;
    return rows[1].n;
}

function shallow_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
"
private def jsArrayCopyFault := letters "export function shallow(x) {
    const rows = [{ n: x }, { n: 2n * x }];
    const copy = rows.toReversed();
    copy[0].n += x;
    return rows[1].n;
}
function shallow_ensures(x, result) {
    return result === 2n * x;
}
"

example : ProgramCorrect tsArrayCopy jsArrayCopy := program_iff.mp (by rfl')
example : ProgramCorrect tsArrayWith jsArrayWith := program_iff.mp (by rfl')
example : ProgramCorrect tsArrayChain jsArrayChain := program_iff.mp (by rfl')

private def bad := (readTS tsArrayCopyFault).get (by rfl')
private theorem wrong : Corresponds tsArrayCopyFault jsArrayCopyFault bad :=
  readPair_iff.mp (by rfl')
example : Counterexample tsArrayCopyFault jsArrayCopyFault bad ⟨1,3⟩ :=
  wrong.exposes (by rfl')
example : ¬ProgramCorrect tsArrayCopyFault jsArrayCopyFault :=
  wrong.refuted (o := ⟨1,3⟩) (by rfl')

example : ArrayOps.withIndex 0 0 = none := by rfl'
example : ArrayOps.withIndex 2 (-2) = some 0 := by rfl'
example : ArrayOps.withIndex 2 (-3) = none := by rfl'
example : ArrayOps.withIndex 2 2 = none := by rfl'
example : ArrayOps.replacing 3 1 = [some 0, none, some 2] := by rfl'

private def compact (code : String) :=
  letters ("export function f(x){const a={rows:[{n:x},{n:2n*x}]};" ++ code ++
    "return a.rows[0].n;}function f_ensures(x,result){return result===2n*x;}")

example : [
    "const b=a.rows.slice();b[0].n+=x;",
    "const b=a.rows.slice(-2,-1);b[0].n+=x;",
    "const b=a.rows.toReversed();b[1].n+=x;",
    "const b=a.rows.with(1,a.rows[0]);b[1].n+=x;",
    "const b=a.rows.with(-2,a.rows[1]);b[0].n+=x;a.rows[0].n+=x;",
    "const b=a.rows.reverse().slice(-1);b[0].n+=x;",
    "const b=a.rows.slice(1,0);a.rows.reverse();",
    "const b=a.rows.toReversed().reverse().with(-1,a.rows[0]);b[1].n+=x;",
    "const b=a.rows.slice(-4294967295,4294967295);b[0].n+=x;"
  ].all (fun code => (readJS (compact code)).any File.verify) = true := by decide +kernel

example : [
    "a.rows.with(2,a.rows[0]);", "a.rows.with(-3,a.rows[1]);",
    "a.rows.slice(1,0).with(0,a.rows[0]);", "a.rows.with(x,a.rows[1]);",
    "a.rows.with(0n,a.rows[0]);", "a.rows.with(1);", "a.rows.with(0,a.rows[0],0);",
    "a.rows.slice(x);", "a.rows.slice(01);", "a.rows.slice(1.5);", "a.rows.slice(0,1,2);",
    "a.rows.toReversed(1);", "a.toReversed();", "a.rows[0].slice();",
    "const r={...a.rows};r.with(0,a.rows[0]);", "a.rows.with(0,{n:missing});",
    "const b=a.rows.slice(1);b[1]=a.rows[0];", "const b=a.rows.slice(2);b[0]=a.rows[0];"
  ].all (fun code => (readJS (compact code)).isNone) = true := by decide +kernel

private def changed := letters "export function shallow(x) {
    const rows = [{ n: x }, { n: 2n * x }];
    const copy = rows.slice();
    copy[0].n += x;
    return rows[1].n;
}
function shallow_ensures(x, result) {
    return result === 2n * x;
}
"
example : (readJS changed).any File.verify = true := by rfl'
example : readPair tsArrayCopyFault changed = none := by decide +kernel

end ECMA.Objects.Graph.ArrayCopyReadTests
