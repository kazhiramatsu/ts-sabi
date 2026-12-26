import ObjectGraphRead

namespace ECMA.Objects.Graph.FreshReadTests
open Source

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

private def tsFresh := letters "export function merge(x: bigint): bigint {
    const first = { n: x, link: { n: 2n * x } };
    const later = { tag: 5n, n: x + 1n };
    const out = Object.assign({}, first, later, { extra: first.n });
    out.n += 5n;
    out.link.n += out.extra;
    return out !== first ? first.n + first.link.n + out.n + out.tag : 0n;
}

function merge_ensures(x: bigint, result: bigint): boolean {
    return result === 5n * x + 11n;
}
"
private def jsFresh := letters "export function merge(x) {
    const first = { n: x, link: { n: 2n * x } };
    const later = { tag: 5n, n: x + 1n };
    const out = Object.assign({}, first, later, { extra: first.n });
    out.n += 5n;
    out.link.n += out.extra;
    return out !== first ? first.n + first.link.n + out.n + out.tag : 0n;
}
function merge_ensures(x, result) {
    return result === 5n * x + 11n;
}
"

private def tsFreshAssign := letters "export function update(x: bigint): bigint {
    const graph = { dst: { link: { n: x }, n: 0n }, other: { n: 2n * x } };
    const saved = graph.dst.link;
    const out = Object.assign(graph.dst, { link: graph.other }, saved);
    out.n += out.link.n;
    return out === graph.dst ? graph.dst.n : 0n;
}

function update_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x;
}
"
private def jsFreshAssign := letters "export function update(x) {
    const graph = { dst: { link: { n: x }, n: 0n }, other: { n: 2n * x } };
    const saved = graph.dst.link;
    const out = Object.assign(graph.dst, { link: graph.other }, saved);
    out.n += out.link.n;
    return out === graph.dst ? graph.dst.n : 0n;
}
function update_ensures(x, result) {
    return result === 3n * x;
}
"

private def tsFreshIndices := letters "export function indexed(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    const metadata = { tag: 1n };
    const table = Object.assign({}, metadata, rows);
    table[1].n += table[0].n;
    return rows[1].n + table.tag;
}

function indexed_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 1n;
}
"
private def jsFreshIndices := letters "export function indexed(x) {
    const rows = [{ n: x }, { n: 2n * x }];
    const metadata = { tag: 1n };
    const table = Object.assign({}, metadata, rows);
    table[1].n += table[0].n;
    return rows[1].n + table.tag;
}
function indexed_ensures(x, result) {
    return result === 3n * x + 1n;
}
"

private def tsFreshFault := letters "export function independent(x: bigint): bigint {
    const a = { n: x };
    const out = Object.assign({}, a);
    out.n += x;
    return a.n;
}

function independent_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
"
private def jsFreshFault := letters "export function independent(x) {
    const a = { n: x };
    const out = Object.assign({}, a);
    out.n += x;
    return a.n;
}
function independent_ensures(x, result) {
    return result === 2n * x;
}
"

private def tsFreshAssignFault := letters "export function same(x: bigint): bigint {
    const a = { n: x };
    const out = Object.assign(a, { n: 2n * x });
    out.n += x;
    return a.n;
}

function same_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
"
private def jsFreshAssignFault := letters "export function same(x) {
    const a = { n: x };
    const out = Object.assign(a, { n: 2n * x });
    out.n += x;
    return a.n;
}
function same_ensures(x, result) {
    return result === 2n * x;
}
"

example : ProgramCorrect tsFresh jsFresh := program_iff.mp (by rfl')
example : ProgramCorrect tsFreshAssign jsFreshAssign := program_iff.mp (by rfl')
example : ProgramCorrect tsFreshIndices jsFreshIndices := program_iff.mp (by rfl')

private def bad := (readTS tsFreshFault).get (by rfl')
private theorem wrong : Corresponds tsFreshFault jsFreshFault bad :=
  readPair_iff.mp (by rfl')
example : Counterexample tsFreshFault jsFreshFault bad ⟨1,1⟩ :=
  wrong.exposes (by rfl')
example : ¬ProgramCorrect tsFreshFault jsFreshFault :=
  wrong.refuted (o := ⟨1,1⟩) (by rfl')

private def badAlias := (readTS tsFreshAssignFault).get (by rfl')
private theorem wrongAlias : Corresponds tsFreshAssignFault jsFreshAssignFault badAlias :=
  readPair_iff.mp (by rfl')
example : Counterexample tsFreshAssignFault jsFreshAssignFault badAlias ⟨1,3⟩ :=
  wrongAlias.exposes (by rfl')
example : ¬ProgramCorrect tsFreshAssignFault jsFreshAssignFault :=
  wrongAlias.refuted (o := ⟨1,3⟩) (by rfl')

private def compact (code : String) :=
  letters ("export function f(x){const a={n:x,b:[{n:x}]};" ++ code ++
    "return a.b[0].n;}function f_ensures(x,result){return result===2n*x;}")

example : [
    "const c=Object.assign({},a);c.b[0].n+=x;",
    "const c=Object.assign({},a.b,{n:x});c[0].n+=c.n;",
    "const c=Object.assign({},a.b,a,a.b);c[0].n+=c.b[0].n;",
    "const c=Object.assign({},a,a,a);c.b[0].n+=c.n;",
    "const c=Object.assign({},a,{n:x+1n});c.b[0].n+=c.n-1n;",
    "const c=Object.assign(a.b[0],{n:x});c.n+=x;",
    "let c=Object.assign({},a);c=a;c.b[0].n+=x;",
    "const c=Object.assign({});a.b[0].n+=x;",
    "const c=Object.assign(a.b);c[0].n+=x;"
  ].all (fun code => (readJS (compact code)).any File.verify) = true := by decide +kernel

example : [
    "const c=Object.assign({},a);c=a;", "const c=Object.assign({},a);c.extra=x;",
    "const c=Object.assign({},a.b);c.length=x;", "const c=Object.assign({},a.b);c[1]=a;",
    "const c=Object.assign(a,{extra:x});", "const c=Object.assign([],a);",
    "const c=Object.assign({},c);", "const c=Object.assign({},x);",
    "const c=Object.assign({},a,,a);", "const c=Object.assign({},a,{n:missing});",
    "const c=Object.assign({},{__proto__:a});", "const c=Object.assign({},a.b);const [r]=c;",
    "const c=Object.assign({},a);const d=Object.assign(c,{newKey:x});"
  ].all (fun code => (readJS (compact code)).isNone) = true := by decide +kernel

private def alias := letters "export function independent(x) {
    const a = { n: x };
    const out = Object.assign(a);
    out.n += x;
    return a.n;
}
function independent_ensures(x, result) {
    return result === 2n * x;
}
"
example : (readJS alias).any File.verify = true := by rfl'
example : readPair tsFreshFault alias = none := by decide +kernel

end ECMA.Objects.Graph.FreshReadTests
