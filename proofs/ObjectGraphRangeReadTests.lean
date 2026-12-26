import ObjectGraphRead

namespace ECMA.Objects.Graph.RangeReadTests
open Source

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

private def tsRange := letters "export function rotate(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }, { n: 4n * x }];
    const first = rows[0];
    const out = rows.copyWithin(1, 0, 3).reverse();
    out[1].n += first.n;
    return out === rows ? rows[0].n + rows[1].n + rows[2].n + rows[3].n : 0n;
}

function rotate_ensures(x: bigint, result: bigint): boolean {
    return result === 8n * x;
}
"
private def jsRange := letters "export function rotate(x) {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }, { n: 4n * x }];
    const first = rows[0];
    const out = rows.copyWithin(1, 0, 3).reverse();
    out[1].n += first.n;
    return out === rows ? rows[0].n + rows[1].n + rows[2].n + rows[3].n : 0n;
}
function rotate_ensures(x, result) {
    return result === 8n * x;
}
"

private def tsRangeFill := letters "export function fill(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    const out = rows.reverse().fill({ n: rows[0].n + 1n }, 1);
    out[1].n += x;
    return out[1] === rows[2] ? out[0].n + rows[2].n : 0n;
}

function fill_ensures(x: bigint, result: bigint): boolean {
    return result === 7n * x + 1n;
}
"
private def jsRangeFill := letters "export function fill(x) {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    const out = rows.reverse().fill({ n: rows[0].n + 1n }, 1);
    out[1].n += x;
    return out[1] === rows[2] ? out[0].n + rows[2].n : 0n;
}
function fill_ensures(x, result) {
    return result === 7n * x + 1n;
}
"

private def tsRangeNegative := letters "export function clip(x: bigint): bigint {
    const values = [x, 2n * x, 3n * x, 4n * x];
    const copy = [...values].copyWithin(-4, -2).fill(1n, -1);
    return copy !== values ? copy[0] + copy[1] + copy[3] + values[3] : 0n;
}

function clip_ensures(x: bigint, result: bigint): boolean {
    return result === 11n * x + 1n;
}
"
private def jsRangeNegative := letters "export function clip(x) {
    const values = [x, 2n * x, 3n * x, 4n * x];
    const copy = [...values].copyWithin(-4, -2).fill(1n, -1);
    return copy !== values ? copy[0] + copy[1] + copy[3] + values[3] : 0n;
}
function clip_ensures(x, result) {
    return result === 11n * x + 1n;
}
"

private def tsRangeFault := letters "export function move(x: bigint): bigint {
    const values = [x, 2n * x, 3n * x, 4n * x];
    values.copyWithin(1, 0, 3);
    return values[3];
}

function move_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
"
private def jsRangeFault := letters "export function move(x) {
    const values = [x, 2n * x, 3n * x, 4n * x];
    values.copyWithin(1, 0, 3);
    return values[3];
}
function move_ensures(x, result) {
    return result === x;
}
"

private def tsRangeFillFault := letters "export function repeat(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    const out = rows.fill(rows[0]);
    out[2].n += x;
    return rows[1].n;
}

function repeat_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
"
private def jsRangeFillFault := letters "export function repeat(x) {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    const out = rows.fill(rows[0]);
    out[2].n += x;
    return rows[1].n;
}
function repeat_ensures(x, result) {
    return result === x;
}
"

example : ProgramCorrect tsRange jsRange := program_iff.mp (by rfl')
example : ProgramCorrect tsRangeFill jsRangeFill := program_iff.mp (by rfl')
example : ProgramCorrect tsRangeNegative jsRangeNegative := program_iff.mp (by rfl')

private def bad := (readTS tsRangeFault).get (by rfl')
private theorem wrong : Corresponds tsRangeFault jsRangeFault bad :=
  readPair_iff.mp (by rfl')
example : Counterexample tsRangeFault jsRangeFault bad ⟨1,3⟩ :=
  wrong.exposes (by rfl')
example : ¬ProgramCorrect tsRangeFault jsRangeFault :=
  wrong.refuted (o := ⟨1,3⟩) (by rfl')

private def shared := (readTS tsRangeFillFault).get (by rfl')
private theorem alias : Corresponds tsRangeFillFault jsRangeFillFault shared :=
  readPair_iff.mp (by rfl')
example : Counterexample tsRangeFillFault jsRangeFillFault shared ⟨1,2⟩ :=
  alias.exposes (by rfl')
example : ¬ProgramCorrect tsRangeFillFault jsRangeFillFault :=
  alias.refuted (o := ⟨1,2⟩) (by rfl')

-- Backward overlap, disjoint rightward copy, identity and odd length.
example : ArrayOps.moves ⟨0,1,3⟩ = [.copy 2 3, .copy 1 2, .copy 0 1] := by rfl'
example : ArrayOps.moves ⟨0,2,2⟩ = [.copy 0 2, .copy 1 3] := by rfl'
example : ArrayOps.moves ⟨1,1,2⟩ = [.copy 1 1, .copy 2 2] := by rfl'
example : ArrayOps.swaps 5 = [.swap 0 4, .swap 1 3] := by rfl'

private def compact (code : String) :=
  letters ("export function f(x){const a={rows:[{n:x},{n:2n*x}]};" ++ code ++
    "return a.rows[0].n;}function f_ensures(x,result){return result===2n*x;}")

example : [
    "a.rows.reverse();", "const v=a.rows.copyWithin(0,1);",
    "a.rows.copyWithin(-2,-1,4294967295);", "a.rows.fill(a.rows[1]);",
    "let v=a.rows;v.fill({n:2n*x},-4294967295,1);", "a.rows.reverse().fill(a.rows[0]);",
    "a.rows.reverse().reverse();a.rows[0].n+=x;", "let v=[...a.rows].reverse();v[1].n+=x;",
    "a.rows.fill({n:2n*x},-0,1);", "const v=a.rows.fill({n:x},1,0);v[0].n+=x;",
    "a.rows.copyWithin(1,0,0);a.rows[0].n+=x;", "const b=[];b.reverse();a.rows.reverse();"
  ].all (fun code => (readJS (compact code)).any File.verify) = true := by decide +kernel

example : [
    "a.reverse();", "a.rows[0].reverse();", "a.rows.reverse(x);", "a.rows.fill();",
    "a.rows.fill(a.rows[0],0,1,2);", "a.rows.fill({n:missing});",
    "a.rows.copyWithin(1);", "a.rows.copyWithin(0,1n);", "a.rows.copyWithin(1.5,0);",
    "a.rows.copyWithin(-4294967296,1);", "a.rows.fill(x,x);", "a.rows.fill(x,01);",
    "a.rows.fill({n:a.rows[0].n++});", "a.rows.reverse().sort();",
    "const b=Object.assign({},a.rows);b.reverse();", "const b={...a.rows};b.copyWithin(0,1);",
    "a.rows.reverse(,);", "a.rows.fill(x,,1);", "a.rows.copyWithin(,1);"
  ].all (fun code => (readJS (compact code)).isNone) = true := by decide +kernel

private def changed := letters "export function move(x) {
    const values = [x, 2n * x, 3n * x, 4n * x];
    values.copyWithin(3, 0, 1);
    return values[3];
}
function move_ensures(x, result) {
    return result === x;
}
"
example : (readJS changed).any File.verify = true := by rfl'
example : readPair tsRangeFault changed = none := by decide +kernel

end ECMA.Objects.Graph.RangeReadTests
