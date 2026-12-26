import ObjectGraphRead

namespace ECMA.Objects.Graph.SpreadReadTests
open Source

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

private def tsSpread := letters "export function clone(x: bigint): bigint {
    const base = { n: x, part: { n: x + 3n } };
    base.n += 2n;
    const copy = { ...base };
    copy.n += 7n;
    copy.part.n += copy.n;
    return copy !== base ? base.n + base.part.n : 0n;
}

function clone_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 14n;
}
"
private def jsSpread := letters "export function clone(x) {
    const base = { n: x, part: { n: x + 3n } };
    base.n += 2n;
    const copy = { ...base };
    copy.n += 7n;
    copy.part.n += copy.n;
    return copy !== base ? base.n + base.part.n : 0n;
}
function clone_ensures(x, result) {
    return result === 3n * x + 14n;
}
"

private def tsArraySpread := letters "export function duplicate(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    const copy = [...rows];
    const shared = copy[0];
    copy[0] = rows[1];
    copy[1].n += 5n;
    shared.n -= 1n;
    return rows !== copy ? rows[0].n + rows[1].n : 0n;
}

function duplicate_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 4n;
}
"
private def jsArraySpread := letters "export function duplicate(x) {
    const rows = [{ n: x }, { n: 2n * x }];
    const copy = [...rows];
    const shared = copy[0];
    copy[0] = rows[1];
    copy[1].n += 5n;
    shared.n -= 1n;
    return rows !== copy ? rows[0].n + rows[1].n : 0n;
}
function duplicate_ensures(x, result) {
    return result === 3n * x + 4n;
}
"

private def tsRest := letters "export function extract(x: bigint): bigint {
    const source = { a: x, child: { n: x + 1n }, spare: { n: 2n * x }, extra: 3n };
    const { a, child: old, ...rest } = source;
    rest.spare.n += a;
    old.n -= rest.extra;
    rest.extra += 10n;
    return source.spare.n + source.child.n + source.extra;
}

function extract_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x + 1n;
}
"
private def jsRest := letters "export function extract(x) {
    const source = { a: x, child: { n: x + 1n }, spare: { n: 2n * x }, extra: 3n };
    const { a, child: old, ...rest } = source;
    rest.spare.n += a;
    old.n -= rest.extra;
    rest.extra += 10n;
    return source.spare.n + source.child.n + source.extra;
}
function extract_ensures(x, result) {
    return result === 4n * x + 1n;
}
"

private def tsSpreadIndices := letters "export function indexed(x: bigint): bigint {
    const row = [x, x + 1n];
    const data = { ...row };
    data[0] += data[1];
    return data[0] - row[0];
}

function indexed_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}
"
private def jsSpreadIndices := letters "export function indexed(x) {
    const row = [x, x + 1n];
    const data = { ...row };
    data[0] += data[1];
    return data[0] - row[0];
}
function indexed_ensures(x, result) {
    return result === x + 1n;
}
"

private def tsSpreadFault := letters "export function shared(x: bigint): bigint {
    const rows = [{ n: x }];
    const copy = [...rows];
    copy[0].n += x;
    return rows[0].n;
}

function shared_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
"
private def jsSpreadFault := letters "export function shared(x) {
    const rows = [{ n: x }];
    const copy = [...rows];
    copy[0].n += x;
    return rows[0].n;
}
function shared_ensures(x, result) {
    return result === x;
}
"

example : ProgramCorrect tsSpread jsSpread := program_iff.mp (by rfl')
example : ProgramCorrect tsArraySpread jsArraySpread := program_iff.mp (by rfl')
example : ProgramCorrect tsRest jsRest := program_iff.mp (by rfl')
example : ProgramCorrect tsSpreadIndices jsSpreadIndices := program_iff.mp (by rfl')

private def bad := (readTS tsSpreadFault).get (by rfl')
private theorem wrong : Corresponds tsSpreadFault jsSpreadFault bad := readPair_iff.mp (by rfl')
example : Counterexample tsSpreadFault jsSpreadFault bad ⟨1,2⟩ := wrong.exposes (by rfl')
example : ¬ProgramCorrect tsSpreadFault jsSpreadFault := wrong.refuted (o := ⟨1,2⟩) (by rfl')

private def compact (code := "const b={...a};b.rows[0].n+=x;") :=
  letters ("export function f(x){const a={n:x,rows:[{n:x}]};" ++ code ++
    "return a.rows[0].n;}function f_ensures(x,result){return result===2n*x;}")

private def paired := letters "export function f(x:bigint):bigint{
  const a={n:x,rows:[{n:x}]};
  const b={...a};
  b.rows[0].n+=x;
  return a.rows[0].n;
}
function f_ensures(x:bigint,result:bigint):boolean{return result===2n*x;}"
example : ProgramCorrect paired (compact) := program_iff.mp (by rfl')
example : readPair paired (compact "const b=a;b.rows[0].n+=x;") = none := by decide +kernel

example : [
    "let b={...a};b.rows[0].n+=x;", "const {n,...r}=a;r.rows[0].n+=n;",
    "const {n:value,...r}=a;r.rows[0].n+=value;", "const {...r}=a;r.rows[0].n+=x;",
    "const b=[...a.rows];b[0].n+=x;", "let cur=a.rows;const c=[...cur];c[0].n+=x;",
    "const b={...a.rows};b[0].n+=x;", "const b={...a,};b.rows[0].n+=x;",
    "const b=[...a.rows,];b[0].n+=x;", "const b={...a};const c={...b};c.rows[0].n+=x;"
  ].all (fun code => (readJS (compact code)).any File.verify) = true :=
  by decide +kernel

example : [
    "const b=[...a];", "const b={...x};", "const b=[...unknown];", "const b=[...b];",
    "const b={. ..a};", "const b={.. .a};", "const b=[.. .a.rows];", "const b={...a,,};",
    "const b=[,...a.rows];", "const b={...a};b=a;", "const b={...a};b.missing=x;",
    "const {n,...r}=a;r.n=x;", "const {n,...r}=a;r.n+=x;", "const {n,...n}=a;",
    "const {...r,n}=a;", "const {n=0n,...r}=a;", "const {unknown,...r}=a;",
    "const {n,...r,}=a;", "const {n,...r}=a;const r=a;", "const {n:.-, ...r}=a;"
  ].all (fun code => (readJS (compact code)).isNone) = true := by decide +kernel

private def tsArrayRest := letters "export function split(x: bigint): bigint {
    const rows = [{ n: x }, { n: x + 10n }, { n: 2n * x }, { n: 1n }];
    const [first, , ...tail] = rows;
    tail[0].n += first.n;
    tail[1] = first;
    tail[1].n += 2n;
    return rows[3] !== tail[1] ? rows[2].n + rows[0].n + rows[3].n : 0n;
}

function split_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x + 3n;
}
"
private def jsArrayRest := letters "export function split(x) {
    const rows = [{ n: x }, { n: x + 10n }, { n: 2n * x }, { n: 1n }];
    const [first, , ...tail] = rows;
    tail[0].n += first.n;
    tail[1] = first;
    tail[1].n += 2n;
    return rows[3] !== tail[1] ? rows[2].n + rows[0].n + rows[3].n : 0n;
}
function split_ensures(x, result) {
    return result === 4n * x + 3n;
}
"

private def tsArrayRestFault := letters "export function detach(x: bigint): bigint {
    const values = [x, 2n * x, 3n * x];
    const [, ...tail] = values;
    tail[0] += x;
    return values[1];
}

function detach_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x;
}
"
private def jsArrayRestFault := letters "export function detach(x) {
    const values = [x, 2n * x, 3n * x];
    const [, ...tail] = values;
    tail[0] += x;
    return values[1];
}
function detach_ensures(x, result) {
    return result === 3n * x;
}
"

example : ProgramCorrect tsArrayRest jsArrayRest := program_iff.mp (by rfl')
private def tailBad := (readTS tsArrayRestFault).get (by rfl')
private theorem badTail : Corresponds tsArrayRestFault jsArrayRestFault tailBad :=
  readPair_iff.mp (by rfl')
example : Counterexample tsArrayRestFault jsArrayRestFault tailBad ⟨1,2⟩ :=
  badTail.exposes (by rfl')
example : ¬ProgramCorrect tsArrayRestFault jsArrayRestFault :=
  badTail.refuted (o := ⟨1,2⟩) (by rfl')

example : [
    "const [...t]=a.rows;t[0].n+=x;", "const [h,...t]=a.rows;h.n+=x;",
    "let [, , ...t]=a.rows;a.rows[0].n+=x;", "let [h,...r]=a.rows;r=a.rows;r[0].n+=x;"
  ].all (fun code => (readJS (compact code)).any File.verify) = true := by decide +kernel

example : [
    "const [h,...t]=a;", "const [h,b,...t]=a.rows;", "const [h,...t]=a.rows;t[0]=h;",
    "const [h,...h]=a.rows;", "const [, ...t,]=a.rows;", "const [h=0n,...t]=a.rows;",
    "const [h, ...t,b]=a.rows;", "const [h, . ..t]=a.rows;", "const [h,...t]=a.rows;h=a;"
  ].all (fun code => (readJS (compact code)).isNone) = true := by decide +kernel

end ECMA.Objects.Graph.SpreadReadTests
