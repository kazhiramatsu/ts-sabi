import ObjectGraphRead

namespace ECMA.Objects.Graph.MapReadTests
open Source

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

private def tsMap := letters "export function prices(x: bigint): bigint {
    let offset = x;
    const values = [x, 2n * x, 3n * x];
    offset += 1n;
    const totals = values.map((item: bigint): bigint => 2n * item + offset);
    offset += x;
    return totals[0] + totals[1] + totals[2];
}

function prices_ensures(x: bigint, result: bigint): boolean {
    return result === 15n * x + 3n;
}
"
private def jsMap := letters "export function prices(x) {
    let offset = x;
    const values = [x, 2n * x, 3n * x];
    offset += 1n;
    const totals = values.map((item) => 2n * item + offset);
    offset += x;
    return totals[0] + totals[1] + totals[2];
}
function prices_ensures(x, result) {
    return result === 15n * x + 3n;
}
"

private def tsMapAlias := letters "export function select(x: bigint): bigint {
    const first = { n: x };
    const second = { n: 2n * x };
    const rows = [first, second, first];
    const selected = rows.map(row => row === first ? second : row);
    selected[0].n += x;
    selected[1] = first;
    return selected[0] === selected[2] ? rows[1].n + selected[1].n : 0n;
}

function select_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x;
}
"
private def jsMapAlias := letters "export function select(x) {
    const first = { n: x };
    const second = { n: 2n * x };
    const rows = [first, second, first];
    const selected = rows.map(row => row === first ? second : row);
    selected[0].n += x;
    selected[1] = first;
    return selected[0] === selected[2] ? rows[1].n + selected[1].n : 0n;
}
function select_ensures(x, result) {
    return result === 4n * x;
}
"

private def tsMapFlat := letters "export function collectItems(x: bigint): bigint {
    const first = { n: x };
    const second = { n: x + 1n };
    const groups = [{ items: [first, second] }, { items: [] }, { items: [first] }];
    const rows = groups.flatMap(group => group.items);
    rows[2].n += rows[1].n;
    return rows[0] === rows[2] ? first.n + second.n : 0n;
}

function collectItems_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 2n;
}
"
private def jsMapFlat := letters "export function collectItems(x) {
    const first = { n: x };
    const second = { n: x + 1n };
    const groups = [{ items: [first, second] }, { items: [] }, { items: [first] }];
    const rows = groups.flatMap(group => group.items);
    rows[2].n += rows[1].n;
    return rows[0] === rows[2] ? first.n + second.n : 0n;
}
function collectItems_ensures(x, result) {
    return result === 3n * x + 2n;
}
"

private def tsMapChain := letters "export function expandValues(x: bigint): bigint {
    const values = [x, x + 1n];
    const out = values.flatMap(v => [v, 2n * v]).reverse().map(x => x + 1n);
    return out[0] + out[1] + out[2] + out[3] + x;
}

function expandValues_ensures(x: bigint, result: bigint): boolean {
    return result === 7n * x + 7n;
}
"
private def jsMapChain := letters "export function expandValues(x) {
    const values = [x, x + 1n];
    const out = values.flatMap(v => [v, 2n * v]).reverse().map(x => x + 1n);
    return out[0] + out[1] + out[2] + out[3] + x;
}
function expandValues_ensures(x, result) {
    return result === 7n * x + 7n;
}
"

private def tsMapFault := letters "export function duplicate(x: bigint): bigint {
    const rows = [{ n: x }];
    const copies = rows.flatMap(row => [row, row]);
    copies[1].n += x;
    return copies[0].n;
}

function duplicate_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
"
private def jsMapFault := letters "export function duplicate(x) {
    const rows = [{ n: x }];
    const copies = rows.flatMap(row => [row, row]);
    copies[1].n += x;
    return copies[0].n;
}
function duplicate_ensures(x, result) {
    return result === x;
}
"

example : ProgramCorrect tsMap jsMap := program_iff.mp (by rfl')
example : ProgramCorrect tsMapAlias jsMapAlias := program_iff.mp (by rfl')
example : ProgramCorrect tsMapFlat jsMapFlat := program_iff.mp (by rfl')
example : ProgramCorrect tsMapChain jsMapChain := program_iff.mp (by rfl')

private def bad := (readTS tsMapFault).get (by rfl')
private theorem wrong : Corresponds tsMapFault jsMapFault bad :=
  readPair_iff.mp (by rfl')
example : Counterexample tsMapFault jsMapFault bad ⟨1,2⟩ := wrong.exposes (by rfl')
example : ¬ProgramCorrect tsMapFault jsMapFault := wrong.refuted (o := ⟨1,2⟩) (by rfl')

private def compact (code : String) :=
  letters ("export function f(x){const a={rows:[{n:x},{n:2n*x}]};" ++ code ++
    "return a.rows[0].n;}function f_ensures(x,result){return result===2n*x;}")

example : [
    "const b=a.rows.map(row=>row);b[0].n+=x;",
    "const b=a.rows.map((x)=>x);b[0].n+=x;",
    "let old=a;const b=a.rows.map(old=>old);b[0].n+=old.rows[0].n;",
    "const b=a.rows.map(a=>a);b[0].n+=a.rows[0].n;",
    "const b=a.rows.map(()=>a.rows[0]);b[1].n+=x;",
    "const b=a.rows.map(row=>row.n);a.rows[0].n+=b[0];",
    "const b=a.rows.map(row=>\nrow===a.rows[1]?a.rows[0]:row);b[1].n+=x;",
    "const b=a.rows.flatMap(v=>[v,v]);b[1].n+=x;",
    "const b=a.rows.flatMap(v=>v);b[0].n+=x;",
    "const b=a.rows.flatMap(()=>a.rows);b[2].n+=x;",
    "const b=a.rows.flatMap(()=>[a.rows]);b[1][0].n+=x;",
    "const b=a.rows.flatMap(()=>[]).map(v=>v);a.rows[0].n+=x;"
  ].all (fun code => (readJS (compact code)).any File.verify) = true := by decide +kernel

-- Malformed arrows, explicit TS syntax in JS, parameter leakage,
-- receiver mutation and unsupported callback bodies never certify.
example : [
    "a.map(v=>v);", "a.rows.map();", "a.rows.map(v);", "a.rows.map(v=>v,x);",
    "a.rows.map((v,i)=>i);", "a.rows.map(v = >v);", "a.rows.map(v=>);",
    "a.rows.map(v\n=>v);", "a.rows.map(v\r  =>v);", "a.rows.map((v)\r\n=>v);",
    "a.rows.map((v:bigint)=>v);", "a.rows.map((v):bigint=>v.n);",
    "a.rows.map(v=>v);v.n+=x;", "a.rows.map(v=>v.unknown);", "a.rows.map(v=>v.n++);",
    "a.rows.map(v=>{return v;});", "a.rows.map(v=>[v]);", "a.rows.flatMap(v=>[v,,v]);",
    "a.rows.flatMap(v=>[v,missing]);", "a.rows.flatMap(v=>a.rows.reverse());",
    "const b=a.rows.flatMap(()=>[]);b[0]=a;"
  ].all (fun code => (readJS (compact code)).isNone) = true := by decide +kernel

private def changed := letters "export function duplicate(x) {
    const rows = [{ n: x }];
    const copies = rows.flatMap(row => [row, row]);
    copies[1].n += x;
    return copies[0].n - x;
}
function duplicate_ensures(x, result) {
    return result === x;
}
"
example : (readJS changed).any File.verify = true := by rfl'
example : readPair tsMapFault changed = none := by decide +kernel

end ECMA.Objects.Graph.MapReadTests
