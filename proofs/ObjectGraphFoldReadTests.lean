import ObjectGraphRead

namespace ECMA.Objects.Graph.FoldReadTests
open Source

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

private def tsFold := letters "export function total(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x + 1n }, { n: 3n * x }];
    return rows.map(row => row.n).reduce((sum: bigint, value: bigint): bigint => sum + value, x);
}

function total_ensures(x: bigint, result: bigint): boolean {
    return result === 7n * x + 1n;
}
"
private def jsFold := letters "export function total(x) {
    const rows = [{ n: x }, { n: 2n * x + 1n }, { n: 3n * x }];
    return rows.map(row => row.n).reduce((sum, value) => sum + value, x);
}
function total_ensures(x, result) {
    return result === 7n * x + 1n;
}
"

private def tsFoldRight := letters "export function directions(x: bigint): bigint {
    const values = [x, 2n * x, 4n * x];
    const left = values.reduce((a, b) => a - b);
    const right = values.reduceRight((a, b) => a - b);
    return right - left;
}

function directions_ensures(x: bigint, result: bigint): boolean {
    return result === 6n * x;
}
"
private def jsFoldRight := letters "export function directions(x) {
    const values = [x, 2n * x, 4n * x];
    const left = values.reduce((a, b) => a - b);
    const right = values.reduceRight((a, b) => a - b);
    return right - left;
}
function directions_ensures(x, result) {
    return result === 6n * x;
}
"

private def tsFoldAlias := letters "export function selectRef(x: bigint): bigint {
    const first = { n: x };
    const second = { n: 2n * x };
    const rows = [first, second, first];
    const selected = rows.reduce((acc, row) => acc === first ? row : acc);
    selected.n += x;
    return selected === second ? second.n + first.n : 0n;
}

function selectRef_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x;
}
"
private def jsFoldAlias := letters "export function selectRef(x) {
    const first = { n: x };
    const second = { n: 2n * x };
    const rows = [first, second, first];
    const selected = rows.reduce((acc, row) => acc === first ? row : acc);
    selected.n += x;
    return selected === second ? second.n + first.n : 0n;
}
function selectRef_ensures(x, result) {
    return result === 4n * x;
}
"

private def tsFoldEmpty := letters "export function emptySeed(x: bigint): bigint {
    const values = [x, 2n * x];
    return values.slice(2).reduceRight((acc, v) => acc + v, x + 1n);
}

function emptySeed_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}
"
private def jsFoldEmpty := letters "export function emptySeed(x) {
    const values = [x, 2n * x];
    return values.slice(2).reduceRight((acc, v) => acc + v, x + 1n);
}
function emptySeed_ensures(x, result) {
    return result === x + 1n;
}
"

private def tsFoldFault := letters "export function weighted(x: bigint): bigint {
    const values = [x, 2n * x, 3n * x];
    return values.reduceRight((acc, v) => 2n * acc + v);
}

function weighted_ensures(x: bigint, result: bigint): boolean {
    return result === 11n * x;
}
"
private def jsFoldFault := letters "export function weighted(x) {
    const values = [x, 2n * x, 3n * x];
    return values.reduceRight((acc, v) => 2n * acc + v);
}
function weighted_ensures(x, result) {
    return result === 11n * x;
}
"

example : ProgramCorrect tsFold jsFold := program_iff.mp (by rfl')
example : ProgramCorrect tsFoldRight jsFoldRight := program_iff.mp (by rfl')
example : ProgramCorrect tsFoldAlias jsFoldAlias := program_iff.mp (by rfl')
example : ProgramCorrect tsFoldEmpty jsFoldEmpty := program_iff.mp (by rfl')

private def bad := (readTS tsFoldFault).get (by rfl')
private theorem wrong : Corresponds tsFoldFault jsFoldFault bad :=
  readPair_iff.mp (by rfl')
example : Counterexample tsFoldFault jsFoldFault bad ⟨1,17⟩ := wrong.exposes (by rfl')
example : ¬ProgramCorrect tsFoldFault jsFoldFault := wrong.refuted (o := ⟨1,17⟩) (by rfl')

-- Omitted and explicit initial arguments differ for the empty case.
-- Evaluation of a dormant callback would fail to find its slot.
private def noSeed (direction : Bool) : ArrayOps.Fold :=
  ⟨direction, 0, .path (.slot 9), none⟩
example (right : Bool) (x : Int) :
    (noSeed right).exec x empty 2 0 (heap (start [array []]) x) =
      some ⟨heap (start [array []]) x, .error (.error .typeError), []⟩ :=
  ArrayOps.Fold.unseeded_empty rfl rfl rfl x empty

private def compact (code : String) :=
  letters ("export function f(x){const a=[x,2n*x];" ++ code ++
    "}function f_ensures(x,result){return result===3n*x;}")

example : [
    "return a.reduce((u,v)=>u+v);", "return a.reduceRight((u,v)=>u+v,0n);",
    "return a.reduce((x,v)=>x+v);", "return a.reduce((u,x)=>u+x);",
    "let b=a.reduce((u,v)=>u+v);return b;",
    "return a.map(v=>v).reduceRight((u,v)=>u+v);",
    "return a.slice(2).reduce((u,v)=>u+v,3n*x);",
    "return a.slice(1).reduce((u,v)=>u+v,x);",
    "return [3n*x].reduceRight((u,v)=>u-v);",
    "const b=a.reduce((u,v)=>u,{n:x});return b.n+2n*x;",
    "const b=a.reduceRight((u,v)=>v);return b+2n*x;"
  ].all (fun code => (readJS (compact code)).any File.verify) = true := by decide +kernel

example : [
    "return [].reduce((a,b)=>a+b);", "return a.slice(2).reduceRight((a,b)=>a+b);",
    "return a.reduce((a,a)=>a);", "return a.reduce(v=>v);",
    "return a.reduce((a,b,c)=>a);", "return a.reduce((a,b)\r\n=>a);",
    "return a.reduce((a,b)=>a,0n,x);", "return a.reduce((a,b)=>a*b);",
    "return a.reduce((a,b)=>a+=b);", "return a.reduce((a,b)=>a,missing);",
    "return a.reduce((a:bigint,b)=>a+b);", "return a.reduce((a,b):bigint=>a+b);",
    "return a.reduce((a,b)=>a+b).reverse();", "return a.reduce();",
    "const u=a.reduce((p,q)=>p+q);return p;"
  ].all (fun code => (readJS (compact code)).isNone) = true := by decide +kernel

private def changed := letters "export function weighted(x) {
    const values = [x, 2n * x, 3n * x];
    return values.reduce((acc, v) => 2n * acc + v);
}
function weighted_ensures(x, result) {
    return result === 11n * x;
}
"
example : (readJS changed).any File.verify = true := by rfl'
example : readPair tsFoldFault changed = none := by decide +kernel

end ECMA.Objects.Graph.FoldReadTests
