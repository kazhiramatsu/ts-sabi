import ObjectGraphRead

namespace ECMA.Objects.Graph.FilterReadTests
open Source

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

private def tsFilter := letters "export function retained(x: bigint): bigint {
    const first = { n: x };
    const second = { n: 2n * x };
    const rows = [first, second, first];
    const matching = rows.filter(row => row === first);
    matching[1].n += x;
    matching[0] = second;
    return rows[0].n + rows[1].n;
}

function retained_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x;
}
"
private def jsFilter := letters "export function retained(x) {
    const first = { n: x };
    const second = { n: 2n * x };
    const rows = [first, second, first];
    const matching = rows.filter(row => row === first);
    matching[1].n += x;
    matching[0] = second;
    return rows[0].n + rows[1].n;
}
function retained_ensures(x, result) {
    return result === 4n * x;
}
"

private def tsFilterNumbers := letters "export function above(x: bigint): bigint {
    const values = [x - 1n, x, x + 1n, x + 2n];
    return values.filter((v: bigint): boolean => v > x).reduce((sum, v) => sum + v, 0n);
}

function above_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x + 3n;
}
"
private def jsFilterNumbers := letters "export function above(x) {
    const values = [x - 1n, x, x + 1n, x + 2n];
    return values.filter((v) => v > x).reduce((sum, v) => sum + v, 0n);
}
function above_ensures(x, result) {
    return result === 2n * x + 3n;
}
"

private def tsFilterChain := letters "export function selectedSum(x: bigint): bigint {
    const first = { n: x };
    const second = { n: x };
    const third = { n: x + 1n };
    const rows = [first, second, third, first];
    const selected = rows.filter(row => row !== second).map(row => row.n);
    return selected.reduceRight((a, b) => 2n * a + b, 0n);
}

function selectedSum_ensures(x: bigint, result: bigint): boolean {
    return result === 7n * x + 2n;
}
"
private def jsFilterChain := letters "export function selectedSum(x) {
    const first = { n: x };
    const second = { n: x };
    const third = { n: x + 1n };
    const rows = [first, second, third, first];
    const selected = rows.filter(row => row !== second).map(row => row.n);
    return selected.reduceRight((a, b) => 2n * a + b, 0n);
}
function selectedSum_ensures(x, result) {
    return result === 7n * x + 2n;
}
"

private def tsFilterEach := letters "export function repeatedUpdate(x: bigint): bigint {
    const first = { n: x };
    const rows = [first, { n: x + 1n }, first];
    rows.filter(row => row.n === x).forEach(row => row.n += x);
    return first.n;
}

function repeatedUpdate_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x;
}
"
private def jsFilterEach := letters "export function repeatedUpdate(x) {
    const first = { n: x };
    const rows = [first, { n: x + 1n }, first];
    rows.filter(row => row.n === x).forEach(row => row.n += x);
    return first.n;
}
function repeatedUpdate_ensures(x, result) {
    return result === 3n * x;
}
"

private def tsFilterFault := letters "export function identicalFields(x: bigint): bigint {
    const left = { n: x };
    const right = { n: x };
    const rows = [left, right];
    rows.filter(row => row === left).forEach(row => row.n += x);
    return right.n;
}

function identicalFields_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
"
private def jsFilterFault := letters "export function identicalFields(x) {
    const left = { n: x };
    const right = { n: x };
    const rows = [left, right];
    rows.filter(row => row === left).forEach(row => row.n += x);
    return right.n;
}
function identicalFields_ensures(x, result) {
    return result === 2n * x;
}
"

example : ProgramCorrect tsFilter jsFilter := program_iff.mp (by rfl')
example : ProgramCorrect tsFilterNumbers jsFilterNumbers := program_iff.mp (by rfl')
example : ProgramCorrect tsFilterChain jsFilterChain := program_iff.mp (by rfl')
example : ProgramCorrect tsFilterEach jsFilterEach := program_iff.mp (by rfl')

private def bad := (readTS tsFilterFault).get (by rfl')
private theorem wrong : Corresponds tsFilterFault jsFilterFault bad :=
  readPair_iff.mp (by rfl')
example : Counterexample tsFilterFault jsFilterFault bad ⟨1,1⟩ := wrong.exposes (by rfl')
example : ¬ProgramCorrect tsFilterFault jsFilterFault := wrong.refuted (o := ⟨1,1⟩) (by rfl')

private def compact (code : String) :=
  letters ("export function f(x){const a=[x-1n,x,x+1n];" ++ code ++
    "}function f_ensures(x,result){return result===x;}")

example : [
    "const b=a.filter(v=>v===x);return b[0];",
    "const b=a.filter(v=>v!==x);return b[1]-1n;",
    "const b=a.filter(v=>v<x);return b[0]+1n;",
    "const b=a.filter(v=>v<=x);return b[1];",
    "const b=a.filter(v=>v>x);return b[0]-1n;",
    "const b=a.filter(v=>v>=x);return b[0];",
    "const b=a.filter(v=>v>x+1n);return b.reduce((u,v)=>u+v,x);",
    "return a.filter(v=>v===x).reduce((a,b)=>a+b);",
    "const b=[a,a].filter(v=>v===a);return b[1][1];",
    "const b=a.filter(x=>x===x);return b[1];",
    "const b=a.filter(()=>x===x);return b[1];"
  ].all (fun code => (readJS (compact code)).any File.verify) = true := by decide +kernel

-- Changes of selected indices across inputs are not guessed.
example : [
    "return a.filter(v=>v>0n).reduce((a,b)=>a+b,0n);",
    "const b=a.filter(v=>v===2n*x);return x;",
    "const b=a.filter(v=>v==x);return x;",
    "const b=a.filter(v=>v);return x;",
    "const b=a.filter(v=>v===x);return b[1];",
    "const b=a.filter(v=>v>x+1n);return b[0];",
    "const b=[a].filter(v=>v<a);return x;",
    "a.filter((v):boolean=>v===x);return x;",
    "a.filter(v\n=>v===x);return x;",
    "a.filter(v=>v===x,x);return x;",
    "a.filter(v=>missing===x);return x;",
    "a.filter(v=>v++>x);return x;"
  ].all (fun code => (readJS (compact code)).isNone) = true := by decide +kernel

private def changed := letters "export function identicalFields(x) {
    const left = { n: x };
    const right = { n: x };
    const rows = [left, right];
    rows.filter(row => row.n === left.n).forEach(row => row.n += x);
    return right.n;
}
function identicalFields_ensures(x, result) {
    return result === 2n * x;
}
"
example : (readJS changed).any File.verify = true := by rfl'
example : readPair tsFilterFault changed = none := by decide +kernel

end ECMA.Objects.Graph.FilterReadTests
