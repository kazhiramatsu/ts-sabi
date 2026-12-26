import ObjectGraphRead

namespace ECMA.Objects.Graph.MergeReadTests
open Source

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

private def tsMerge := letters "export function overlay(x: bigint): bigint {
    const a = { n: x, tag: 1n, child: { n: x } };
    const b = { n: 2n * x, other: x + 1n };
    const combined = { ...a, ...b, n: x + 3n };
    combined.child.n += combined.n;
    return a.child.n + combined.other;
}

function overlay_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 4n;
}
"
private def jsMerge := letters "export function overlay(x) {
    const a = { n: x, tag: 1n, child: { n: x } };
    const b = { n: 2n * x, other: x + 1n };
    const combined = { ...a, ...b, n: x + 3n };
    combined.child.n += combined.n;
    return a.child.n + combined.other;
}
function overlay_ensures(x, result) {
    return result === 3n * x + 4n;
}
"

private def tsMergeArray := letters "export function insert(x: bigint): bigint {
    const first = [{ n: x }, { n: 2n * x }];
    const second = [{ n: x + 1n }];
    const rows = [second[0], ...first, ...second, first[0]];
    rows[0].n += rows[1].n;
    rows[1] = rows[2];
    rows[4].n += 2n;
    return rows[0] === rows[3] ? first[0].n + second[0].n : 0n;
}

function insert_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 3n;
}
"
private def jsMergeArray := letters "export function insert(x) {
    const first = [{ n: x }, { n: 2n * x }];
    const second = [{ n: x + 1n }];
    const rows = [second[0], ...first, ...second, first[0]];
    rows[0].n += rows[1].n;
    rows[1] = rows[2];
    rows[4].n += 2n;
    return rows[0] === rows[3] ? first[0].n + second[0].n : 0n;
}
function insert_ensures(x, result) {
    return result === 3n * x + 3n;
}
"

private def tsMergeFault := letters "export function overwrite(x: bigint): bigint {
    const a = { row: { n: x } };
    const b = { row: { n: 2n * x } };
    const merged = { ...a, ...b };
    merged.row.n += x;
    return a.row.n;
}

function overwrite_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
"
private def jsMergeFault := letters "export function overwrite(x) {
    const a = { row: { n: x } };
    const b = { row: { n: 2n * x } };
    const merged = { ...a, ...b };
    merged.row.n += x;
    return a.row.n;
}
function overwrite_ensures(x, result) {
    return result === 2n * x;
}
"

example : ProgramCorrect tsMerge jsMerge := program_iff.mp (by rfl')
example : ProgramCorrect tsMergeArray jsMergeArray := program_iff.mp (by rfl')

private def bad := (readTS tsMergeFault).get (by rfl')
private theorem wrong : Corresponds tsMergeFault jsMergeFault bad :=
  readPair_iff.mp (by rfl')
example : Counterexample tsMergeFault jsMergeFault bad ⟨1,1⟩ :=
  wrong.exposes (by rfl')
example : ¬ProgramCorrect tsMergeFault jsMergeFault :=
  wrong.refuted (o := ⟨1,1⟩) (by rfl')

private def compact (code : String) :=
  letters ("export function f(x){const a={n:x,rows:[{n:x}]};" ++ code ++
    "return a.rows[0].n;}function f_ensures(x,result){return result===2n*x;}")

example : [
    "let b={...a,...a};b.rows[0].n+=x;", "const b={...a,x};b.rows[0].n+=b.x;",
    "const b={v:a.n,...a.rows,...a,};b[0].n+=b.v;",
    "const b=[a.rows[0],...a.rows,];b[1].n+=x;",
    "const b=[...a.rows,...a.rows];b[0].n+=b[1].n;",
    "const b={...a,p:a.rows[0]};const {n,...r}=b;r.p.n+=n;",
    "let c=a.rows;const b=[a.rows[0],...c,a.rows[0]];b[2].n+=x;",
    "const b={...a,n:a.rows[0].n+1n};b.rows[0].n+=b.n-1n;",
    "const b=[x,...a.rows];const [n,...r]=b;r[0].n+=n;"
  ].all (fun code => (readJS (compact code)).any File.verify) = true := by decide +kernel

-- A later write never licenses an invalid earlier read.
example : [
    "const b={...missing,...a};", "const b={...a,...x};", "const b=[...a.rows,...a];",
    "const b={...a,n:missing,...a};", "const b={n:a.notHere,...a};",
    "const b={...a,n:b.n};", "const b={...a,__proto__:a};", "const b={...a,...b};",
    "const b={...a,. ..a};", "const b={...a,,...a};", "const b=[...a.rows,,x];",
    "const b=[...a.rows,x,,];", "const b={...a,a.n};", "const b={...a,n:};",
    "const b=[...a.rows,x];b[2]=x;", "const b={...a,...a};b=a;"
  ].all (fun code => (readJS (compact code)).isNone) = true := by decide +kernel

private def ts := letters "export function f(x:bigint):bigint{
  const a={n:x,rows:[{n:x}]};
  const b={...a,n:x+1n};
  b.rows[0].n+=b.n-1n;
  return a.rows[0].n;
}
function f_ensures(x:bigint,result:bigint):boolean{return result===2n*x;}"
example : ProgramCorrect ts (compact "const b={...a,n:x+1n};b.rows[0].n+=b.n-1n;") :=
  program_iff.mp (by rfl')
example : readPair ts (compact "const b={n:x+1n,...a};b.rows[0].n+=b.n-1n;") = none :=
  by decide +kernel

end ECMA.Objects.Graph.MergeReadTests
