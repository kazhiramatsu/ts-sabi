import ObjectGraphRead

namespace ECMA.Objects.Graph.LiteralReadTests
open Source

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

private def tsLiteral := letters "export function save(x: bigint): bigint {
    const a = { n: x };
    const b = { n: 2n * x };
    let cursor = a;
    cursor.n += 3n;
    const box = { current: cursor, nested: [{ row: cursor, saved: cursor.n }] };
    cursor = b;
    box.current.n += cursor.n;
    return box.nested[0].row === a ? box.nested[0].saved + a.n : 0n;
}

function save_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x + 6n;
}
"
private def jsLiteral := letters "export function save(x) {
    const a = { n: x };
    const b = { n: 2n * x };
    let cursor = a;
    cursor.n += 3n;
    const box = { current: cursor, nested: [{ row: cursor, saved: cursor.n }] };
    cursor = b;
    box.current.n += cursor.n;
    return box.nested[0].row === a ? box.nested[0].saved + a.n : 0n;
}
function save_ensures(x, result) {
    return result === 4n * x + 6n;
}
"

private def tsLiteralPattern := letters "export function pick(x: bigint): bigint {
    const rows = [{ n: x }, { n: x + 1n }, { n: 2n * x }];
    const { list: [first, , last], tag } = { list: rows, tag: x + 3n };
    const current = { ...first, cache: [...rows] };
    current.cache[2].n += tag;
    return first.n + last.n + current.n;
}

function pick_ensures(x: bigint, result: bigint): boolean {
    return result === 5n * x + 3n;
}
"
private def jsLiteralPattern := letters "export function pick(x) {
    const rows = [{ n: x }, { n: x + 1n }, { n: 2n * x }];
    const { list: [first, , last], tag } = { list: rows, tag: x + 3n };
    const current = { ...first, cache: [...rows] };
    current.cache[2].n += tag;
    return first.n + last.n + current.n;
}
function pick_ensures(x, result) {
    return result === 5n * x + 3n;
}
"

private def tsLiteralFault := letters "export function detach(x: bigint): bigint {
    const pair = { head: { n: x }, rest: { n: x + 1n } };
    const { head: saved, ...tail } = pair;
    let { rest: target } = tail;
    const history = [target, saved];
    target = saved;
    history[0].n += x;
    return target.n;
}

function detach_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
"
private def jsLiteralFault := letters "export function detach(x) {
    const pair = { head: { n: x }, rest: { n: x + 1n } };
    const { head: saved, ...tail } = pair;
    let { rest: target } = tail;
    const history = [target, saved];
    target = saved;
    history[0].n += x;
    return target.n;
}
function detach_ensures(x, result) {
    return result === 2n * x;
}
"

example : ProgramCorrect tsLiteral jsLiteral := program_iff.mp (by rfl')
example : ProgramCorrect tsLiteralPattern jsLiteralPattern := program_iff.mp (by rfl')

private def bad := (readTS tsLiteralFault).get (by rfl')
private theorem wrong : Corresponds tsLiteralFault jsLiteralFault bad :=
  readPair_iff.mp (by rfl')
example : Counterexample tsLiteralFault jsLiteralFault bad ⟨1,1⟩ :=
  wrong.exposes (by rfl')
example : ¬ProgramCorrect tsLiteralFault jsLiteralFault :=
  wrong.refuted (o := ⟨1,1⟩) (by rfl')

private def compact (code : String) :=
  letters ("export function f(x){const a={n:x,b:[{n:x}]};" ++ code ++
    "return a.b[0].n;}function f_ensures(x,result){return result===2n*x;}")

example : [
    "const {b}=a;b[0].n+=x;", "const {b:r,}=a;r[0].n+=x;",
    "const {b:[r]}=a;r.n+=x;", "const {b:[{n}],}=a;a.b[0].n+=n;",
    "const [r,]=a.b;r.n+=x;", "let [r]=a.b;const q={r};r=a.b[0];q.r.n+=x;",
    "let [r]=a.b;const q=[[r],[r]];q[0][0].n+=q[1][0].n;",
    "const {b:[r,...tail],...others}=a;r.n+=others.n;",
    "const {q:[r]}={q:[a.b[0]]};r.n+=x;",
    "let r=a.b[0];const p={v:r.n,r};r=a;p.r.n+=p.v;",
    "a.b[0].n+=1n;const p={v:a.b[0].n};a.b[0].n+=p.v-2n;",
    "let r=a.b;const q=[{v:r[0]},...r];q[0].v.n+=q[1].n;"
  ].all (fun code => (readJS (compact code)).any File.verify) = true := by decide +kernel

example : [
    "const [r]=a;", "const [r]={...a.b};", "const {n:[r]}=a;",
    "const {b:[r,s]}=a;", "const {b:[r,r]}=a;", "const {b:[r]}=a;r=a;",
    "const {b:[r,...s,]}=a;", "const {b:[r,...s,s]}=a;", "const {b:[r=0n]}=a;",
    "const {b:[r],...r}=a;", "const {b:[x]}=a;", "const {b:[a]}=a;",
    "let r=a;const q={v:[r,q]};", "let r=a;const q={v:[r,,r]};",
    "let r=a;const q={v:{r,r}};", "let r=a;const q=[{__proto__:r}];",
    "let r=a;const q=[{v:r.n=1n}];", "let r=a;const q=[...r];",
    "let r=a;const q=[{v:r.nope}];", "let r=a;const q={v:[r,missing]};"
  ].all (fun code => (readJS (compact code)).isNone) = true := by decide +kernel

-- Swapping a captured reference for a copy changes the predicted state.
private def ts := letters "export function f(x:bigint):bigint{
  const a={n:x,b:[{n:x}]};
  const {b:[r]}=a;
  const q={r};
  q.r.n+=x;
  return a.b[0].n;
}
function f_ensures(x:bigint,result:bigint):boolean{return result===2n*x;}"
example : ProgramCorrect ts (compact "const {b:[r]}=a;const q={r};q.r.n+=x;") :=
  program_iff.mp (by rfl')
example : readPair ts (compact "const {b:[r]}=a;const q={r:{...r}};q.r.n+=x;") = none :=
  by decide +kernel

end ECMA.Objects.Graph.LiteralReadTests
