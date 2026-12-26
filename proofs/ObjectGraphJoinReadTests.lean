import ObjectGraphRead

namespace ECMA.Objects.Graph.JoinReadTests
open Source

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

private def tsJoin := letters "export function append(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    const copy = rows.concat(rows, { n: x + 1n });
    copy[2].n += copy[4].n;
    copy[1] = copy[0];
    return copy[0] === rows[0] ? rows[0].n + rows[1].n + copy[4].n : 0n;
}

function append_ensures(x: bigint, result: bigint): boolean {
    return result === 5n * x + 2n;
}
"
private def jsJoin := letters "export function append(x) {
    const rows = [{ n: x }, { n: 2n * x }];
    const copy = rows.concat(rows, { n: x + 1n });
    copy[2].n += copy[4].n;
    copy[1] = copy[0];
    return copy[0] === rows[0] ? rows[0].n + rows[1].n + copy[4].n : 0n;
}
function append_ensures(x, result) {
    return result === 5n * x + 2n;
}
"

private def tsJoinFlat := letters "export function flatten(x: bigint): bigint {
    const first = { n: x };
    const second = { n: 2n * x };
    const layers = [[[first]], [[second], [first]]];
    const rows = layers.flat(2);
    rows[2].n += rows[1].n;
    return rows[0] === rows[2] ? first.n + second.n : 0n;
}

function flatten_ensures(x: bigint, result: bigint): boolean {
    return result === 5n * x;
}
"
private def jsJoinFlat := letters "export function flatten(x) {
    const first = { n: x };
    const second = { n: 2n * x };
    const layers = [[[first]], [[second], [first]]];
    const rows = layers.flat(2);
    rows[2].n += rows[1].n;
    return rows[0] === rows[2] ? first.n + second.n : 0n;
}
function flatten_ensures(x, result) {
    return result === 5n * x;
}
"

private def tsJoinZero := letters "export function copyOuter(x: bigint): bigint {
    const groups = [[x, 2n * x], [3n * x]];
    const copy = groups.flat(0);
    copy[0][0] += x;
    copy[1] = copy[0];
    return groups[0][0] + groups[1][0];
}

function copyOuter_ensures(x: bigint, result: bigint): boolean {
    return result === 5n * x;
}
"
private def jsJoinZero := letters "export function copyOuter(x) {
    const groups = [[x, 2n * x], [3n * x]];
    const copy = groups.flat(0);
    copy[0][0] += x;
    copy[1] = copy[0];
    return groups[0][0] + groups[1][0];
}
function copyOuter_ensures(x, result) {
    return result === 5n * x;
}
"

private def tsJoinChain := letters "export function flattenTail(x: bigint): bigint {
    const nested = [[x, 2n * x], [3n * x]];
    const result = nested.concat([[4n * x]]).flat().toReversed().slice(1);
    return result[0] + result[1] + result[2];
}

function flattenTail_ensures(x: bigint, result: bigint): boolean {
    return result === 6n * x;
}
"
private def jsJoinChain := letters "export function flattenTail(x) {
    const nested = [[x, 2n * x], [3n * x]];
    const result = nested.concat([[4n * x]]).flat().toReversed().slice(1);
    return result[0] + result[1] + result[2];
}
function flattenTail_ensures(x, result) {
    return result === 6n * x;
}
"

private def tsJoinFault := letters "export function repeated(x: bigint): bigint {
    const rows = [{ n: x }];
    const copy = rows.concat(rows);
    copy[1].n += x;
    return rows[0].n;
}

function repeated_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
"
private def jsJoinFault := letters "export function repeated(x) {
    const rows = [{ n: x }];
    const copy = rows.concat(rows);
    copy[1].n += x;
    return rows[0].n;
}
function repeated_ensures(x, result) {
    return result === x;
}
"

example : ProgramCorrect tsJoin jsJoin := program_iff.mp (by rfl')
example : ProgramCorrect tsJoinFlat jsJoinFlat := program_iff.mp (by rfl')
example : ProgramCorrect tsJoinZero jsJoinZero := program_iff.mp (by rfl')
example : ProgramCorrect tsJoinChain jsJoinChain := program_iff.mp (by rfl')

private def bad := (readTS tsJoinFault).get (by rfl')
private theorem wrong : Corresponds tsJoinFault jsJoinFault bad :=
  readPair_iff.mp (by rfl')
example : Counterexample tsJoinFault jsJoinFault bad ⟨1,2⟩ :=
  wrong.exposes (by rfl')
example : ¬ProgramCorrect tsJoinFault jsJoinFault :=
  wrong.refuted (o := ⟨1,2⟩) (by rfl')

private def compact (code : String) :=
  letters ("export function f(x){const a={rows:[{n:x},{n:2n*x}]};" ++ code ++
    "return a.rows[0].n;}function f_ensures(x,result){return result===2n*x;}")

example : [
    "const b=a.rows.concat();b[0].n+=x;",
    "const b=a.rows.concat(a.rows);b[2].n+=x;",
    "const b=a.rows.concat([a.rows[1]],a.rows[0]);b[3].n+=x;",
    "const b=a.rows.concat(x);b[0].n+=b[2];",
    "const b=a.rows.concat({n:x});b[0].n+=b[2].n;",
    "const b=[a.rows].concat([a.rows]);b[1][0].n+=x;",
    "const b=[a.rows].flat();b[0].n+=x;",
    "const b=[[a.rows]].flat(2);b[0].n+=x;",
    "const b=[[a.rows]].flat().flat();b[0].n+=x;",
    "const b=[[a.rows]].flat(-1);b[0][0][0].n+=x;",
    "const b=[a.rows,[],[]].flat(3);b[0].n+=x;",
    "const b=[a.rows].flat(0);b[0][0].n+=x;"
  ].all (fun code => (readJS (compact code)).any File.verify) = true := by decide +kernel

example : [
    "a.concat(a.rows);", "a.rows[0].flat();", "a.rows.flat(x);", "a.rows.flat(1n);",
    "a.rows.flat(1.5);", "a.rows.flat(1,2);", "a.rows.flat(01);", "a.rows.flat(4294967296);",
    "a.rows.concat(missing);", "a.rows.concat(a.rows[2]);", "a.rows.concat(,a.rows);",
    "const b=a.rows.concat();b[2]=a;", "const b=a.rows.concat([,a.rows]);",
    "const b=[a.rows].flat(0);b[1]=a;", "const b=[a.rows].flat();b[2]=a;",
    "const r={...a.rows};r.concat(a.rows);", "a.rows[0]=a.rows;a.rows.flat(10);"
  ].all (fun code => (readJS (compact code)).isNone) = true := by decide +kernel

private def changed := letters "export function repeated(x) {
    const rows = [{ n: x }];
    const copy = rows.concat({ n: rows[0].n });
    copy[1].n += x;
    return rows[0].n;
}
function repeated_ensures(x, result) {
    return result === x;
}
"
example : (readJS changed).any File.verify = true := by rfl'
example : readPair tsJoinFault changed = none := by decide +kernel

end ECMA.Objects.Graph.JoinReadTests
