import ObjectGraphRead

namespace ECMA.Objects.Graph.CaptureReadTests
open Source

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

private def tsValue := letters "export function replace(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    let cursor = rows[0];
    rows[0] = { ...cursor, n: cursor.n + rows[1].n };
    cursor = { n: cursor.n + 1n };
    rows[1] = cursor;
    cursor.n += 2n;
    return rows[0] !== rows[1] ? rows[0].n + rows[1].n : 0n;
}

function replace_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x + 3n;
}
"
private def jsValue := letters "export function replace(x) {
    const rows = [{ n: x }, { n: 2n * x }];
    let cursor = rows[0];
    rows[0] = { ...cursor, n: cursor.n + rows[1].n };
    cursor = { n: cursor.n + 1n };
    rows[1] = cursor;
    cursor.n += 2n;
    return rows[0] !== rows[1] ? rows[0].n + rows[1].n : 0n;
}
function replace_ensures(x, result) {
    return result === 4n * x + 3n;
}
"

private def tsValueAssign := letters "export function snapshot(x: bigint): bigint {
    const pair = { left: { n: x, tag: 2n }, right: { n: x + 4n, tag: 7n } };
    const saved = pair.left;
    Object.assign(pair.left, { n: pair.right.n }, { tag: pair.left.n });
    pair.left.n += 1n;
    return saved.n + pair.left.tag;
}

function snapshot_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x + 5n;
}
"
private def jsValueAssign := letters "export function snapshot(x) {
    const pair = { left: { n: x, tag: 2n }, right: { n: x + 4n, tag: 7n } };
    const saved = pair.left;
    Object.assign(pair.left, { n: pair.right.n }, { tag: pair.left.n });
    pair.left.n += 1n;
    return saved.n + pair.left.tag;
}
function snapshot_ensures(x, result) {
    return result === 2n * x + 5n;
}
"

private def tsValueFault := letters "export function capture(x: bigint): bigint {
    const graph = { dst: { link: { n: x }, n: 3n }, other: { n: 2n * x } };
    Object.assign(graph.dst, { link: graph.other }, graph.dst.link);
    return graph.dst.n;
}

function capture_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
"
private def jsValueFault := letters "export function capture(x) {
    const graph = { dst: { link: { n: x }, n: 3n }, other: { n: 2n * x } };
    Object.assign(graph.dst, { link: graph.other }, graph.dst.link);
    return graph.dst.n;
}
function capture_ensures(x, result) {
    return result === 2n * x;
}
"

example : ProgramCorrect tsValue jsValue := program_iff.mp (by rfl')
example : ProgramCorrect tsValueAssign jsValueAssign := program_iff.mp (by rfl')

private def bad := (readTS tsValueFault).get (by rfl')
private theorem wrong : Corresponds tsValueFault jsValueFault bad :=
  readPair_iff.mp (by rfl')
example : Counterexample tsValueFault jsValueFault bad ⟨1,1⟩ :=
  wrong.exposes (by rfl')
example : ¬ProgramCorrect tsValueFault jsValueFault :=
  wrong.refuted (o := ⟨1,1⟩) (by rfl')

-- A hypothetical write to an earlier argument is rejected whenever it
-- changes a captured address. An unaffected receiver can still be read.
private def k : Key := .str [110]
private def store := start [record [(k, .ref 3)], record [], record []]
private def update : Stmt := .set (.root 2) k (.path (.root 4))
example : canDelay store [] [update] [.root 2, .field (.root 2) k] = false := by rfl'
example : canDelay store [] [update] [.root 2] = true := by rfl'

private def compact (code : String) :=
  letters ("export function f(x){const a={n:x,b:[{n:x}]};" ++ code ++
    "return a.b[0].n;}function f_ensures(x,result){return result===2n*x;}")

example : [
    "a.b[0]={n:2n*x};", "a.b[0]={...a.b[0],n:a.n+x};",
    "a.b=[{n:a.b[0].n+x}];", "a.b=[...a.b];a.b[0].n+=x;",
    "Object.assign(a.b[0],{n:a.n+x});",
    "Object.assign(a.b[0],{n:3n*x},{n:a.b[0].n+x},);",
    "Object.assign(a,{b:[{n:x+a.n}]});", "Object.assign(a.b,[{n:2n*x}]);",
    "let r=a.b[0];r={...r,n:r.n+x};a.b[0]=r;",
    "let r=a.b;r=[{n:a.n+x}];a.b=r;"
  ].all (fun code => (readJS (compact code)).any File.verify) = true := by decide +kernel

example : [
    "Object.assign(a,{unknown:x});", "Object.assign(a,{},,a);", "Object.assign(a,{n:a.nope});",
    "Object.assign(a,{b:a.b},{b:missing});", "Object.assign(a,{__proto__:a});",
    "Object.assign(a.b,[a.b[0],a.b[0]]);", "Object.assign(a.b[0],{n:a.n++});",
    "a.b[1]={n:x};", "a.b[0]={n:a.n=1n};", "a.b[0]+={n:x};",
    "a.b=[a.b[0],,a.b[0]];", "const r=a.b;r=[a.b[0]];",
    "a.b[0]={n:() => x};", "a.b[0]={get n(){return x;}};"
  ].all (fun code => (readJS (compact code)).isNone) = true := by decide +kernel

private def changed := letters "export function capture(x) {
    const graph = { dst: { link: { n: x }, n: 3n }, other: { n: 2n * x } };
    Object.assign(graph.dst, { link: graph.other });
    Object.assign(graph.dst, graph.dst.link);
    return graph.dst.n;
}
function capture_ensures(x, result) {
    return result === 2n * x;
}
"
example : (readJS changed).any File.verify = true := by rfl'
example : readPair tsValueFault changed = none := by decide +kernel

end ECMA.Objects.Graph.CaptureReadTests
