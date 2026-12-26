import ObjectGraphRead

namespace ECMA.Objects.Graph.PatternReadTests
open Source

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

private def tsPattern := letters "export function swap(x: bigint): bigint {
    const pair = { left: { n: x }, right: { n: x + 1n } };
    let a = pair.left;
    let b = pair.right;
    [a, b] = [b, a];
    a.n += 2n * x;
    return b === pair.left ? pair.right.n : 0n;
}

function swap_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 1n;
}
"
private def jsPattern := letters "export function swap(x) {
    const pair = { left: { n: x }, right: { n: x + 1n } };
    let a = pair.left;
    let b = pair.right;
    [a, b] = [b, a];
    a.n += 2n * x;
    return b === pair.left ? pair.right.n : 0n;
}
function swap_ensures(x, result) {
    return result === 3n * x + 1n;
}
"

private def tsPatternRest := letters "export function remaining(x: bigint): bigint {
    const pair = { a: x, b: 2n * x, c: 3n * x };
    const box = { tail: { b: 0n, c: 0n } };
    ({ a: pair.b, ...box.tail } = pair);
    return box.tail.b + box.tail.c;
}

function remaining_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x;
}
"
private def jsPatternRest := letters "export function remaining(x) {
    const pair = { a: x, b: 2n * x, c: 3n * x };
    const box = { tail: { b: 0n, c: 0n } };
    ({ a: pair.b, ...box.tail } = pair);
    return box.tail.b + box.tail.c;
}
function remaining_ensures(x, result) {
    return result === 4n * x;
}
"

private def tsPatternArray := letters "export function shift(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    let tail = rows;
    [rows[1], ...tail] = rows;
    tail[0].n += 1n;
    tail[1] = rows[0];
    return tail !== rows ? rows[0].n + rows[2].n : 0n;
}

function shift_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x + 1n;
}
"
private def jsPatternArray := letters "export function shift(x) {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    let tail = rows;
    [rows[1], ...tail] = rows;
    tail[0].n += 1n;
    tail[1] = rows[0];
    return tail !== rows ? rows[0].n + rows[2].n : 0n;
}
function shift_ensures(x, result) {
    return result === 4n * x + 1n;
}
"

private def tsPatternFault := letters "export function forward(x: bigint): bigint {
    const rows = [x, 2n * x, 3n * x];
    [rows[1], rows[2]] = rows;
    return rows[2];
}

function forward_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
"
private def jsPatternFault := letters "export function forward(x) {
    const rows = [x, 2n * x, 3n * x];
    [rows[1], rows[2]] = rows;
    return rows[2];
}
function forward_ensures(x, result) {
    return result === 2n * x;
}
"

example : ProgramCorrect tsPattern jsPattern := program_iff.mp (by rfl')
example : ProgramCorrect tsPatternRest jsPatternRest := program_iff.mp (by rfl')
example : ProgramCorrect tsPatternArray jsPatternArray := program_iff.mp (by rfl')

private def bad := (readTS tsPatternFault).get (by rfl')
private theorem wrong : Corresponds tsPatternFault jsPatternFault bad :=
  readPair_iff.mp (by rfl')
example : Counterexample tsPatternFault jsPatternFault bad ⟨1,1⟩ :=
  wrong.exposes (by rfl')
example : ¬ProgramCorrect tsPatternFault jsPatternFault :=
  wrong.refuted (o := ⟨1,1⟩) (by rfl')

private def compact (code : String) :=
  letters ("export function f(x){const a={n:x,b:[{n:x},{n:2n*x}]};" ++ code ++
    "return a.b[0].n;}function f_ensures(x,result){return result===2n*x;}")

example : [
    "[a.b[0],a.b[1]]=[a.b[1],a.b[0]];",
    "[,a.b[0]]=a.b;", "([,a.b[0],]=a.b);", "({b:[,a.b[0]]}=a);",
    "({b:[,{n:a.b[0].n}]}=a);", "let n=0n;({n}=a);a.b[0].n+=n;",
    "let x1=a.b[1];[x1]=a.b;x1.n+=x;",
    "let tail=a.b;[,...tail]=a.b;a.b[0]=tail[0];",
    "let r=a;({...r}=a);r.b[0].n+=x;",
    "let src=a;let n=0n;({b:src,n}=src);a.b[0].n+=n;",
    "let cur=a.b[0];[cur,cur.n]=[a.b[1],x];a.b[0].n+=cur.n;",
    "let cur=a.b[0];[cur.n,cur]=[2n*x,a.b[1]];"
  ].all (fun code => (readJS (compact code)).any File.verify) = true := by decide +kernel

example : [
    "[a.b[0]]=a;", "[a.b[2]]=a.b;", "[a.b[0],a.b[1],a.b[0]]=a.b;",
    "[x]=a.b;", "[a]=a.b;", "[missing]=a.b;", "const r=a.b[0];[r]=a.b;",
    "let r=a.b;[...r,]=a.b;", "let r=a.b;[...r,r]=a.b;", "[...a.b,a.b]=a.b;",
    "[...missing]=a.b;", "[...a.b]=a;", "({...a.b,}=a);", "({n:a.nope}=a);",
    "({b:[x]}=a);", "({n:x}=a);", "({n:a.n=1n}=a);", "{n:a.n}=a;",
    "[a.b[0].n++]=a.b;", "[a.b[0].n]=[a.n++];", "[a.b[0].n]=[,,x];"
  ].all (fun code => (readJS (compact code)).isNone) = true := by decide +kernel

-- Snapshotting before the write restores the original second element.
private def snapshot := letters "export function forward(x) {
    const rows = [x, 2n * x, 3n * x];
    [rows[1], rows[2]] = [...rows];
    return rows[2];
}
function forward_ensures(x, result) {
    return result === 2n * x;
}
"
example : (readJS snapshot).any File.verify = true := by rfl'
example : readPair tsPatternFault snapshot = none := by decide +kernel

end ECMA.Objects.Graph.PatternReadTests
