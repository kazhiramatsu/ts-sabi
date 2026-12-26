import ObjectGraphRead

namespace ECMA.Objects.Graph.EachReadTests
open Source

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

private def tsEach := letters "export function accrue(x: bigint): bigint {
    const first = { n: x };
    const second = { n: 2n * x };
    const rows = [first, second, first];
    let total = 0n;
    rows.forEach(row => {
        total += row.n;
        row.n += x;
    });
    return total + first.n + second.n;
}

function accrue_ensures(x: bigint, result: bigint): boolean {
    return result === 11n * x;
}
"
private def jsEach := letters "export function accrue(x) {
    const first = { n: x };
    const second = { n: 2n * x };
    const rows = [first, second, first];
    let total = 0n;
    rows.forEach(row => {
        total += row.n;
        row.n += x;
    });
    return total + first.n + second.n;
}
function accrue_ensures(x, result) {
    return result === 11n * x;
}
"

private def tsEachLive := letters "export function visitLive(x: bigint): bigint {
    const rows = [x, 2n * x, 3n * x];
    let total = 0n;
    rows.forEach((v: bigint): void => {
        total += v;
        rows[1] += v;
        rows[2] -= v;
    });
    return total + rows[1] + rows[2];
}

function visitLive_ensures(x: bigint, result: bigint): boolean {
    return result === 8n * x;
}
"
private def jsEachLive := letters "export function visitLive(x) {
    const rows = [x, 2n * x, 3n * x];
    let total = 0n;
    rows.forEach((v) => {
        total += v;
        rows[1] += v;
        rows[2] -= v;
    });
    return total + rows[1] + rows[2];
}
function visitLive_ensures(x, result) {
    return result === 8n * x;
}
"

private def tsEachRedirect := letters "export function redirect(x: bigint): bigint {
    const original = [x, 2n * x, 3n * x];
    const other = [5n * x];
    let rows = original;
    let total = 0n;
    rows.forEach(v => {
        rows = other;
        total += v;
        rows[0] += x;
    });
    return total + rows[0] + original[0];
}

function redirect_ensures(x: bigint, result: bigint): boolean {
    return result === 15n * x;
}
"
private def jsEachRedirect := letters "export function redirect(x) {
    const original = [x, 2n * x, 3n * x];
    const other = [5n * x];
    let rows = original;
    let total = 0n;
    rows.forEach(v => {
        rows = other;
        total += v;
        rows[0] += x;
    });
    return total + rows[0] + original[0];
}
function redirect_ensures(x, result) {
    return result === 15n * x;
}
"

private def tsEachChain := letters "export function sumCopies(x: bigint): bigint {
    const values = [x, x + 1n];
    let total = 0n;
    values.flatMap(v => [v, 2n * v]).forEach(v => total += v);
    return total;
}

function sumCopies_ensures(x: bigint, result: bigint): boolean {
    return result === 6n * x + 3n;
}
"
private def jsEachChain := letters "export function sumCopies(x) {
    const values = [x, x + 1n];
    let total = 0n;
    values.flatMap(v => [v, 2n * v]).forEach(v => total += v);
    return total;
}
function sumCopies_ensures(x, result) {
    return result === 6n * x + 3n;
}
"

private def tsEachFault := letters "export function sumLive(x: bigint): bigint {
    const rows = [x, x];
    let total = 0n;
    rows.forEach(v => {
        rows[1] += v;
        total += v;
    });
    return total;
}

function sumLive_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
"
private def jsEachFault := letters "export function sumLive(x) {
    const rows = [x, x];
    let total = 0n;
    rows.forEach(v => {
        rows[1] += v;
        total += v;
    });
    return total;
}
function sumLive_ensures(x, result) {
    return result === 2n * x;
}
"

example : ProgramCorrect tsEach jsEach := program_iff.mp (by rfl')
example : ProgramCorrect tsEachLive jsEachLive := program_iff.mp (by rfl')
example : ProgramCorrect tsEachRedirect jsEachRedirect := program_iff.mp (by rfl')
example : ProgramCorrect tsEachChain jsEachChain := program_iff.mp (by rfl')

private def bad := (readTS tsEachFault).get (by rfl')
private theorem wrong : Corresponds tsEachFault jsEachFault bad :=
  readPair_iff.mp (by rfl')
example : Counterexample tsEachFault jsEachFault bad ⟨1,3⟩ := wrong.exposes (by rfl')
example : ¬ProgramCorrect tsEachFault jsEachFault := wrong.refuted (o := ⟨1,3⟩) (by rfl')

-- The first visit redirects the second. A local increment of the
-- parameter never writes the element it was copied from.
private def compact (code : String) :=
  letters ("export function f(x){const a=[x,2n*x];let total=0n;" ++ code ++
    "return total;}function f_ensures(x,result){return result===3n*x;}")

example : [
    "a.forEach(v=>total+=v);", "a.forEach(v=>(total+=v));",
    "a.forEach((v)=>{total+=v;});", "a.forEach(()=>{});total=a[0]+a[1];",
    "a.forEach(v=>v+=x);total=a[0]+a[1];",
    "a.forEach(x=>total+=x);", "a.forEach(total=>total+=x);total=a[0]+a[1];",
    "a.forEach(v=>{v+=x;total+=v;total-=x;});",
    "a.forEach(()=>{total+=a[0];a[0]+=x;});",
    "a.reverse().forEach(v=>total+=v);", "a.flatMap(v=>[v]).forEach(v=>total+=v);",
    "const b=[...a];b.forEach(v=>{b[0]=x;total+=v;});",
    "const b=[{n:x},{n:2n*x}];b.forEach(v=>{total+=v.n;v.n+=x;});",
    "const b=[];b.forEach(v=>total+=v);total=a[0]+a[1];"
  ].all (fun code => (readJS (compact code)).any File.verify) = true := by decide +kernel

example : [
    "a.forEach();", "a.forEach(v);", "a.forEach(v=>total+=v,a);",
    "a.forEach((v,i)=>total+=i);", "a.forEach(v\r\n=>total+=v);",
    "a.forEach((v:bigint)=>total+=v);", "a.forEach(v=>{return v;});",
    "a.forEach(v=>total+=v);total=v;", "a.forEach(v=>a=v);",
    "a.forEach(v=>a[2]=v);", "a.forEach(v=>a[1]={n:v});",
    "a.forEach(v=>{a.reverse();});", "a.forEach(v=>{total+=v;throw x;});",
    "const b=a.forEach(v=>total+=v);", "a.forEach(v=>total+=v).reverse();",
    "const b={n:x};b.forEach(v=>total+=v);", "a.forEach(v=>a.length=0);"
  ].all (fun code => (readJS (compact code)).isNone) = true := by decide +kernel

private def changed := letters "export function sumLive(x) {
    const rows = [x, x];
    let total = 0n;
    rows.forEach(v => {
        rows[0] += v;
        total += v;
    });
    return total;
}
function sumLive_ensures(x, result) {
    return result === 2n * x;
}
"
example : (readJS changed).any File.verify = true := by rfl'
example : readPair tsEachFault changed = none := by decide +kernel

end ECMA.Objects.Graph.EachReadTests
