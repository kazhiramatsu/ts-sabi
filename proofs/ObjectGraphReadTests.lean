import ObjectGraphRead

namespace ECMA.Objects.Graph.ReadTests
open Source

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

private def tsSpec := letters "export function transfer(x: bigint): bigint {
    const pair = { left: { balance: x, fee: 1n }, right: { balance: 2n * x, fee: 3n } };
    const old = pair.left;
    pair.left = pair.right;
    pair.left.balance += old.fee;
    old.balance -= pair.right.fee;
    return pair.left === pair.right ? pair.right.balance + old.balance : 0n;
}

function transfer_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x - 2n && result < 3n * x;
}
"
private def jsSpec := letters "export function transfer(x) {
    const pair = { left: { balance: x, fee: 1n }, right: { balance: 2n * x, fee: 3n } };
    const old = pair.left;
    pair.left = pair.right;
    pair.left.balance += old.fee;
    old.balance -= pair.right.fee;
    return pair.left === pair.right ? pair.right.balance + old.balance : 0n;
}
function transfer_ensures(x, result) {
    return result === 3n * x - 2n && result < 3n * x;
}
"

private def tsArray := letters "export function reorder(x: bigint): bigint {
    const rows = [{ n: x, extra: 2n }, { n: x + 1n, extra: 3n }];
    const table = { rows, backup: rows[0] };
    const first = table.rows[0];
    table.rows[0] = table.rows[1];
    table.rows[1].n += first.extra;
    table.backup.n -= table.rows[0].extra;
    return first !== rows[0] ? table.rows[0].n - first.n : 0n;
}

function reorder_ensures(x: bigint, result: bigint): boolean {
    return result === 6n;
}
"
private def jsArray := letters "export function reorder(x) {
    const rows = [{ n: x, extra: 2n }, { n: x + 1n, extra: 3n }];
    const table = { rows, backup: rows[0] };
    const first = table.rows[0];
    table.rows[0] = table.rows[1];
    table.rows[1].n += first.extra;
    table.backup.n -= table.rows[0].extra;
    return first !== rows[0] ? table.rows[0].n - first.n : 0n;
}
function reorder_ensures(x, result) {
    return result === 6n;
}
"

private def tsCopy := letters "export function snapshot(x: bigint): bigint {
    const before = { n: x + 1n };
    const after = { n: x + 100n };
    const dst = { n: 2n * x, later: before };
    const source = { later: after };
    Object.assign(dst, source, dst.later);
    dst.later.n += dst.n;
    return dst.n + after.n;
}

function snapshot_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 102n;
}
"
private def jsCopy := letters "export function snapshot(x) {
    const before = { n: x + 1n };
    const after = { n: x + 100n };
    const dst = { n: 2n * x, later: before };
    const source = { later: after };
    Object.assign(dst, source, dst.later);
    dst.later.n += dst.n;
    return dst.n + after.n;
}
function snapshot_ensures(x, result) {
    return result === 3n * x + 102n;
}
"

private def tsVector := letters "export function replace(x: bigint): bigint {
    const a = [x, x + 1n, 2n * x];
    const b = [2n * x, x - 1n];
    const holder = { rows: [a, b] };
    Object.assign(holder.rows[0], b);
    a[2] += holder.rows[0][1];
    b[1] = 5n;
    return a[0] + a[1] + a[2];
}

function replace_ensures(x: bigint, result: bigint): boolean {
    return result === 6n * x - 2n;
}
"
private def jsVector := letters "export function replace(x) {
    const a = [x, x + 1n, 2n * x];
    const b = [2n * x, x - 1n];
    const holder = { rows: [a, b] };
    Object.assign(holder.rows[0], b);
    a[2] += holder.rows[0][1];
    b[1] = 5n;
    return a[0] + a[1] + a[2];
}
function replace_ensures(x, result) {
    return result === 6n * x - 2n;
}
"

private def tsIdentity := letters "export function identify(x: bigint): bigint {
    const left = { n: x };
    const right = { n: x };
    const pair = { current: left, previous: left };
    pair.current = left === right ? left : right;
    pair.current.n += 4n;
    return pair.previous === left ? pair.current.n - left.n : 0n;
}

function identify_ensures(x: bigint, result: bigint): boolean {
    return result >= 4n && result <= 4n;
}
"
private def jsIdentity := letters "export function identify(x) {
    const left = { n: x };
    const right = { n: x };
    const pair = { current: left, previous: left };
    pair.current = left === right ? left : right;
    pair.current.n += 4n;
    return pair.previous === left ? pair.current.n - left.n : 0n;
}
function identify_ensures(x, result) {
    return result >= 4n && result <= 4n;
}
"

private def tsFault := letters "export function shallow(x: bigint): bigint {
    const item = { n: x };
    const left = { item };
    const right = { item: { n: x } };
    Object.assign(right, left);
    right.item.n += x;
    return item.n;
}

function shallow_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
"
private def jsFault := letters "export function shallow(x) {
    const item = { n: x };
    const left = { item };
    const right = { item: { n: x } };
    Object.assign(right, left);
    right.item.n += x;
    return item.n;
}
function shallow_ensures(x, result) {
    return result === x;
}
"

private def tsBound := letters "export function limit(x: bigint): bigint {
    const row = [x, 1n];
    row[0] += row[1];
    return row[0];
}

function limit_ensures(x: bigint, result: bigint): boolean {
    return result <= 1000000000000000000000000000000n;
}
"
private def jsBound := letters "export function limit(x) {
    const row = [x, 1n];
    row[0] += row[1];
    return row[0];
}
function limit_ensures(x, result) {
    return result <= 1000000000000000000000000000000n;
}
"

example : ProgramCorrect tsSpec jsSpec := program_iff.mp (by rfl')
example : ProgramCorrect tsArray jsArray := program_iff.mp (by rfl')
example : ProgramCorrect tsCopy jsCopy := program_iff.mp (by rfl')
example : ProgramCorrect tsVector jsVector := program_iff.mp (by rfl')
example : ProgramCorrect tsIdentity jsIdentity := program_iff.mp (by rfl')

private def bad := (readTS tsFault).get (by rfl')
private theorem wrong : Corresponds tsFault jsFault bad := readPair_iff.mp (by rfl')
example : Counterexample tsFault jsFault bad ⟨1,2⟩ := wrong.exposes (by rfl')
example : ¬ProgramCorrect tsFault jsFault := wrong.refuted (o := ⟨1,2⟩) (by rfl')

-- This violation occurs beyond all numbers with fewer than 31 digits.
private def bound := (readTS tsBound).get (by rfl')
private def violation : Observation :=
  ⟨1000000000000000000000000000000, 1000000000000000000000000000001⟩
private theorem limited : Corresponds tsBound jsBound bound := readPair_iff.mp (by rfl')
example : Counterexample tsBound jsBound bound violation := limited.exposes (by rfl')
example : ¬ProgramCorrect tsBound jsBound := limited.refuted (o := violation) (by rfl')

example : readJS tsSpec = none := by decide +kernel
example : readTS jsSpec = none := by decide +kernel
example : readPair tsSpec jsFault = none := by decide +kernel

private def compact (ops := "a.b[0].n+=x;") (result := "a.b[0].n")
    (init := "const a={b:[{n:x}]};") (post := "result===2n*x") :=
  letters ("export function f(x){" ++ init ++ ops ++ "return " ++ result ++
    ";}function f_ensures(x,result){return " ++ post ++ ";}")

private def paired := letters "export function f(x:bigint):bigint{
  const a={b:[{n:x}]};
  a.b[0].n+=x;
  return a.b[0].n;
}
function f_ensures(x:bigint,result:bigint):boolean{
  return result===2n*x;
}"

example : ProgramCorrect paired (compact) := program_iff.mp (by rfl')
example : readPair paired (compact "a.b[0].n-=x;") = none := by decide +kernel
example : readPair paired (compact (post := "result===x")) = none := by decide +kernel
example : ["\n", "\r", "\r\n"].all (fun br =>
    (readJS (compact (result := br ++ "a.b[0].n"))).isNone) = true := by decide +kernel

example : [
    "a.x=x;", "a.b[1]=a.b[0];", "a.b.length=x;", "a.b[0].n+ =x;", "a.b[0].n-=x*x;",
    "a.b[0n].n=x;", "a.b[00].n=x;", "a.b[-1].n=x;", "a.b[x].n=x;", "a.b[0].n++;",
    "const a={b:[]};", "const y=unknown;", "Object.assign(a.b[0],a);",
    "Object.assign(a,missing);", "Object.assign(a.b,a.b,,a.b);", "a.b.push(a.b[0]);"
  ].all (fun code => (readJS (compact code)).isNone) = true := by decide +kernel

example : [
    "const a={__proto__:null,b:[{n:x}]};", "const a={b:[{n:x,n:0n}]};",
    "const a={b:[{n:x},,]};", "const a={b:[{n:x},...x]};", "const a={b:[{n:a}]};",
    "const a={b:[{get n(){return x;}}]};", "const a={b:[{n:1}]};",
    "const a={b:[{n:01n}]};", "const a={b:[{n:x}]};const Object=a;"
  ].all (fun init => (readJS (compact (init := init))).isNone) = true := by decide +kernel

example : [
    "a", "a.b[0]", "a.b[0].missing", "a.b[0].n.n", "a.b.length", "a.b[1].n",
    "x===x?x:1n", "a.b[0]==a?x:1n", "a.b[0].n*x", "a.b[0].n+0"
  ].all (fun v => (readJS (compact (result := v))).isNone) = true := by decide +kernel

-- Local mutable references and numeric snapshots, including captures
-- after an object update and assignments that change the selected array.
private def tsBindings := letters "export function select(x: bigint): bigint {
    const table = { rows: [{ n: x }, { n: 3n * x + 7n }] };
    let cursor = table.rows[0];
    cursor.n += x;
    const saved = cursor;
    cursor = table.rows[1];
    let subtotal = saved.n;
    cursor.n -= subtotal;
    const after = cursor;
    cursor = saved;
    subtotal += after.n;
    cursor.n += 4n;
    return saved !== after ? subtotal + cursor.n : 0n;
}

function select_ensures(x: bigint, result: bigint): boolean {
    return result === 5n * x + 11n;
}
"
private def jsBindings := letters "export function select(x) {
    const table = { rows: [{ n: x }, { n: 3n * x + 7n }] };
    let cursor = table.rows[0];
    cursor.n += x;
    const saved = cursor;
    cursor = table.rows[1];
    let subtotal = saved.n;
    cursor.n -= subtotal;
    const after = cursor;
    cursor = saved;
    subtotal += after.n;
    cursor.n += 4n;
    return saved !== after ? subtotal + cursor.n : 0n;
}
function select_ensures(x, result) {
    return result === 5n * x + 11n;
}
"

private def tsBindingArray := letters "export function exchange(x: bigint): bigint {
    const a = [x, x + 1n];
    const b = [2n * x, x - 3n];
    let current = a;
    current[0] += 7n;
    const old = current;
    current = b;
    const prior = current[0];
    Object.assign(current, old);
    old[1] += prior;
    return current !== old ? old[1] + current[0] + prior : 0n;
}

function exchange_ensures(x: bigint, result: bigint): boolean {
    return result === 6n * x + 8n;
}
"
private def jsBindingArray := letters "export function exchange(x) {
    const a = [x, x + 1n];
    const b = [2n * x, x - 3n];
    let current = a;
    current[0] += 7n;
    const old = current;
    current = b;
    const prior = current[0];
    Object.assign(current, old);
    old[1] += prior;
    return current !== old ? old[1] + current[0] + prior : 0n;
}
function exchange_ensures(x, result) {
    return result === 6n * x + 8n;
}
"

private def tsBindingLiteral := letters "export function swap(x: bigint): bigint {
    let current = { n: x };
    let reserve = { n: x + 1n };
    const old = current;
    current = reserve;
    reserve = old;
    current.n += reserve.n;
    reserve.n -= x;
    return old === reserve ? current.n + reserve.n : 0n;
}

function swap_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x + 1n;
}
"
private def jsBindingLiteral := letters "export function swap(x) {
    let current = { n: x };
    let reserve = { n: x + 1n };
    const old = current;
    current = reserve;
    reserve = old;
    current.n += reserve.n;
    reserve.n -= x;
    return old === reserve ? current.n + reserve.n : 0n;
}
function swap_ensures(x, result) {
    return result === 2n * x + 1n;
}
"

private def tsBindingFault := letters "export function capture(x: bigint): bigint {
    const pair = { left: { n: x }, right: { n: 0n } };
    let cursor = pair.left;
    cursor.n += 1n;
    const cached = cursor.n;
    cursor = pair.right;
    pair.left = cursor;
    cursor.n = cached - 1n;
    return pair.right.n;
}

function capture_ensures(x: bigint, result: bigint): boolean {
    return result === 0n;
}
"
private def jsBindingFault := letters "export function capture(x) {
    const pair = { left: { n: x }, right: { n: 0n } };
    let cursor = pair.left;
    cursor.n += 1n;
    const cached = cursor.n;
    cursor = pair.right;
    pair.left = cursor;
    cursor.n = cached - 1n;
    return pair.right.n;
}
function capture_ensures(x, result) {
    return result === 0n;
}
"

example : ProgramCorrect tsBindings jsBindings := program_iff.mp (by rfl')
example : ProgramCorrect tsBindingArray jsBindingArray := program_iff.mp (by rfl')
example : ProgramCorrect tsBindingLiteral jsBindingLiteral := program_iff.mp (by rfl')

private def captured := (readTS tsBindingFault).get (by rfl')
private theorem incorrect : Corresponds tsBindingFault jsBindingFault captured :=
  readPair_iff.mp (by rfl')
example : Counterexample tsBindingFault jsBindingFault captured ⟨1,1⟩ :=
  incorrect.exposes (by rfl')
example : ¬ProgramCorrect tsBindingFault jsBindingFault :=
  incorrect.refuted (o := ⟨1,1⟩) (by rfl')

example : [
    "let b=a;const late={p:b};", "let b=a.b[0];b.n+=x;", "let b=a.b;const c=b;b=a.b;c[0].n+=x;",
    "const saved=a.b[0].n;let b=saved;b+=x;a.b[0].n=b;",
    "a.b[0].n+=x;const c=a.b[0];let b=c.n;b-=x;c.n+=b;"
  ].all (fun code => (readJS (compact code)).isSome) = true := by decide +kernel

example : [
    "let b;", "let b=b;", "let b=c;let c=a;", "b=a;let b=a;", "let b=a;let b=a;",
    "let b=a;const b=a;", "let a=a;", "let x=a;", "let Object=a;", "let b=a;b+=x;",
    "const b=a.b[0];b=a.b[0];", "let c=a;const b=c;b=c;", "let b=x;b.n=x;",
    "let b=a;const c=b.b[0].n;c+=x;", "let b=a;Object.assign(b.b[0],b);",
    "let b=a;b=a.b[1];", "let b=a;const late={p:missing};"
  ].all (fun code => (readJS (compact code)).isNone) = true := by decide +kernel

end ECMA.Objects.Graph.ReadTests
