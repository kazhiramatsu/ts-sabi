import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

const fixtures = [
  ["graphSpec", `export function transfer(x: bigint): bigint {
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
`, true],
  ["graphArray", `export function reorder(x: bigint): bigint {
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
`, true],
  ["graphCopy", `export function snapshot(x: bigint): bigint {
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
`, true],
  ["graphVector", `export function replace(x: bigint): bigint {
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
`, true],
  ["graphIdentity", `export function identify(x: bigint): bigint {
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
`, true],
  ["graphFault", `export function shallow(x: bigint): bigint {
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
`, false],
  ["graphBound", `export function limit(x: bigint): bigint {
    const row = [x, 1n];
    row[0] += row[1];
    return row[0];
}

function limit_ensures(x: bigint, result: bigint): boolean {
    return result <= 1000000000000000000000000000000n;
}
`, false],
  ["graphBindings", `export function select(x: bigint): bigint {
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
`, true],
  ["graphBindingArray", `export function exchange(x: bigint): bigint {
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
`, true],
  ["graphBindingLiteral", `export function swap(x: bigint): bigint {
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
`, true],
  ["graphBindingFault", `export function capture(x: bigint): bigint {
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
`, false],
  ["graphSpread", `export function clone(x: bigint): bigint {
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
`, true],
  ["graphArraySpread", `export function duplicate(x: bigint): bigint {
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
`, true],
  ["graphRest", `export function extract(x: bigint): bigint {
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
`, true],
  ["graphSpreadIndices", `export function indexed(x: bigint): bigint {
    const row = [x, x + 1n];
    const data = { ...row };
    data[0] += data[1];
    return data[0] - row[0];
}

function indexed_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}
`, true],
  ["graphSpreadFault", `export function shared(x: bigint): bigint {
    const rows = [{ n: x }];
    const copy = [...rows];
    copy[0].n += x;
    return rows[0].n;
}

function shared_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
`, false],
  ["graphArrayRest", `export function split(x: bigint): bigint {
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
`, true],
  ["graphArrayRestFault", `export function detach(x: bigint): bigint {
    const values = [x, 2n * x, 3n * x];
    const [, ...tail] = values;
    tail[0] += x;
    return values[1];
}

function detach_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x;
}
`, false],
  ["graphMerge", `export function overlay(x: bigint): bigint {
    const a = { n: x, tag: 1n, child: { n: x } };
    const b = { n: 2n * x, other: x + 1n };
    const combined = { ...a, ...b, n: x + 3n };
    combined.child.n += combined.n;
    return a.child.n + combined.other;
}

function overlay_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 4n;
}
`, true],
  ["graphMergeArray", `export function insert(x: bigint): bigint {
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
`, true],
  ["graphMergeFault", `export function overwrite(x: bigint): bigint {
    const a = { row: { n: x } };
    const b = { row: { n: 2n * x } };
    const merged = { ...a, ...b };
    merged.row.n += x;
    return a.row.n;
}

function overwrite_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
`, false],
  ["graphLiteral", `export function save(x: bigint): bigint {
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
`, true],
  ["graphLiteralPattern", `export function pick(x: bigint): bigint {
    const rows = [{ n: x }, { n: x + 1n }, { n: 2n * x }];
    const { list: [first, , last], tag } = { list: rows, tag: x + 3n };
    const current = { ...first, cache: [...rows] };
    current.cache[2].n += tag;
    return first.n + last.n + current.n;
}

function pick_ensures(x: bigint, result: bigint): boolean {
    return result === 5n * x + 3n;
}
`, true],
  ["graphLiteralFault", `export function detach(x: bigint): bigint {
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
`, false],
  ["graphValue", `export function replace(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    let cursor = rows[0];
    rows[0] = { ...cursor, n: cursor.n + rows[1].n };
    cursor = { n: cursor.n + 1n };
    rows[1] = cursor;
    cursor.n += 2n;
    return rows[0] !== rows[1] ? rows[0].n + rows[1].n : 0n;
}

function replace_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x + 3n;
}
`, true],
  ["graphValueAssign", `export function snapshot(x: bigint): bigint {
    const pair = { left: { n: x, tag: 2n }, right: { n: x + 4n, tag: 7n } };
    const saved = pair.left;
    Object.assign(pair.left, { n: pair.right.n }, { tag: pair.left.n });
    pair.left.n += 1n;
    return saved.n + pair.left.tag;
}

function snapshot_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x + 5n;
}
`, true],
  ["graphValueFault", `export function capture(x: bigint): bigint {
    const graph = { dst: { link: { n: x }, n: 3n }, other: { n: 2n * x } };
    Object.assign(graph.dst, { link: graph.other }, graph.dst.link);
    return graph.dst.n;
}

function capture_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
`, false],
  ["graphFresh", `export function merge(x: bigint): bigint {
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
`, true],
  ["graphFreshAssign", `export function update(x: bigint): bigint {
    const graph = { dst: { link: { n: x }, n: 0n }, other: { n: 2n * x } };
    const saved = graph.dst.link;
    const out = Object.assign(graph.dst, { link: graph.other }, saved);
    out.n += out.link.n;
    return out === graph.dst ? graph.dst.n : 0n;
}

function update_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x;
}
`, true],
  ["graphFreshIndices", `export function indexed(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    const metadata = { tag: 1n };
    const table = Object.assign({}, metadata, rows);
    table[1].n += table[0].n;
    return rows[1].n + table.tag;
}

function indexed_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 1n;
}
`, true],
  ["graphFreshFault", `export function independent(x: bigint): bigint {
    const a = { n: x };
    const out = Object.assign({}, a);
    out.n += x;
    return a.n;
}

function independent_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
`, false],
  ["graphFreshAssignFault", `export function same(x: bigint): bigint {
    const a = { n: x };
    const out = Object.assign(a, { n: 2n * x });
    out.n += x;
    return a.n;
}

function same_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
`, false],
  ["graphPattern", `export function swap(x: bigint): bigint {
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
`, true],
  ["graphPatternRest", `export function remaining(x: bigint): bigint {
    const pair = { a: x, b: 2n * x, c: 3n * x };
    const box = { tail: { b: 0n, c: 0n } };
    ({ a: pair.b, ...box.tail } = pair);
    return box.tail.b + box.tail.c;
}

function remaining_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x;
}
`, true],
  ["graphPatternArray", `export function shift(x: bigint): bigint {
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
`, true],
  ["graphPatternFault", `export function forward(x: bigint): bigint {
    const rows = [x, 2n * x, 3n * x];
    [rows[1], rows[2]] = rows;
    return rows[2];
}

function forward_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
`, false],
];
const modules = [];
for (const [name, source] of fixtures) {
  if (readFileSync(new URL("../objects/" + name + ".ts", import.meta.url), "utf8") !== source) {
    throw Error("Unexpected graph fixture " + name);
  }
  modules.push(source);
}

const first = [
  "pair.left.a = pair.right.a;",
  "pair.left.list[0] = pair.left.b;",
  "pair.left.list = pair.right.list;",
  "Object.assign(pair.right.a, pair.left.b, saved);",
  "pair.right.a = pair.left.a === saved ? other : saved;",
];
const second = [
  "Object.assign(pair.left, pair.right);",
  "Object.assign(pair.left.list, pair.right.list);",
  "Object.assign(pair.left.list[1], pair.left.list[0], pair.right.a);",
  "Object.assign(pair.right, pair.left, pair.right);",
  "pair.left.list[1] = pair.right.a;",
  "pair.left = pair.right;",
];
const last = [
  "pair.left.list[1].n += saved.p;",
  "saved.n -= pair.left.a.n;",
  "pair.right.b.p = 3n * pair.left.list[0].n + x;",
];
const tests = [
  "pair.left.a === pair.right.a", "saved !== pair.left.list[0]", "pair.right.list === rows",
];
const specs = ["result === x", "result > 0n", "result <= 2n * x"];
for (const alias of ["one", "two"]) {
  for (const a of first) {
    for (const b of second) {
      for (const c of last) {
        for (const test of tests) {
          const spec = specs[(modules.length + first.indexOf(a)) % specs.length];
          modules.push(`export function inspect(x: bigint): bigint {
    const one = { n: x, p: 2n * x + 1n };
    const two = { n: x + 1n, p: -x };
    const other = { n: 7n, p: x + 2n };
    const rows = [${alias}, two, one];
    const saved = rows[0];
    const pair = { left: { a: one, b: two, list: rows }, right: { a: other, b: one, list: [two, one, other] } };
    ${a}
    ${b}
    ${c}
    return ${test} ? pair.left.a.n + saved.p : pair.right.list[0].n - pair.right.b.p;
}

function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${spec};
}
`);
        }
      }
    }
  }
}

// Rebind local references, save snapshots before and after writes,
// and pass the new and old targets to Object.assign.
const cursors = ["rows[0]", "rows[1]", "reserve"];
const next = ["rows[0]", "rows[1]", "reserve", "current === reserve ? rows[1] : reserve"];
const edits = [
  "current.n += total;",
  "current.p = saved.n + total;",
  "Object.assign(current, saved);",
  "Object.assign(rows[1], current, saved);",
  "rows[0] = current;",
];
const finish = [
  "current = saved;",
  "total -= current.p;",
  "saved.n += later.n;",
  "current = saved !== later ? rows[0] : reserve;",
];
for (const start of cursors) {
  for (const advance of next) {
    for (const edit of edits) {
      for (const change of finish) {
        modules.push(`export function inspect(x: bigint): bigint {
    const rows = [{ n: x, p: 2n * x }, { n: 1n - x, p: 3n }];
    const reserve = { n: 2n * x, p: x + 5n };
    let current = ${start};
    const snapshot = current.n;
    current.n += x;
    let total = snapshot + current.n;
    const saved = current;
    current = ${advance};
    const later = current;
    ${edit}
    total += snapshot;
    ${change}
    return current === saved ? saved.n + total : current.p - snapshot;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
      }
    }
  }
}

// Combine read-before-copy, rest exclusions, shallow aliasing and
// post-copy rebinding. No built-ins or iterator methods are patched.
for (const chosen of ["base", "reserve"]) {
  for (const init of ["current.n += x;", "current.child.n -= x;", "current.rows[0] = current.child;"]) {
    for (const pattern of ["n, ...rest", "n, extra, ...rest", "extra: n, ...rest", "extra: n, n: old, ...rest"]) {
      for (const final of [
        "copy.child.n += n;", "list[0].n += n;", "rest.rows[0] = reserve.child;",
        "copy.n -= n;", "list[0] = copy.child;",
      ]) {
        modules.push(`export function inspect(x: bigint): bigint {
    const base = { n: x, extra: 1n, child: { n: x + 2n }, rows: [{ n: 2n * x }] };
    const reserve = { n: 1n - x, extra: x, child: { n: 7n }, rows: [{ n: x }] };
    let current = ${chosen};
    ${init}
    const copy = { ...current };
    const { ${pattern} } = copy;
    const list = [...rest.rows];
    ${final}
    return list[0] === current.child ? copy.n + rest.child.n : current.rows[0].n - list[0].n;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
      }
    }
  }
}

// Elided positions still advance the built-in iterator. Retain all
// references, including those reached only through the extracted tail.
for (const pattern of ["...tail", "first, ...tail", ", ...tail",
  "first, , ...tail", ", second, ...tail", ", , , ...tail",
  "first, , , , ...tail", ", , , , , ...tail"]) {
  const skip = pattern.split(",").length - 1;
  const writes = ["rows[0].n += x;"];
  if (skip < 4) {
    writes.push("tail[0].n += x;", "tail[0] = rows[0];", "rows[1] = tail[0];");
  }
  for (const update of writes) {
    for (const count of ["x", "x + 1n"]) {
      modules.push(`export function inspect(x: bigint): bigint {
    const rows = [{ n: ${count} }, { n: -x }, { n: 2n * x }, { n: 5n }];
    const [${pattern}] = rows;
    ${update}
    return rows !== tail ? rows[0].n + rows[1].n + rows[2].n + rows[3].n : 0n;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
    }
  }
}

// Overwrites change the value while retaining the first key position.
// Array indices from an object spread still precede the string keys.
for (const parts of [
  "...a, ...b", "...b, ...a", "...b, ...a, ...b", "...a, ...b, row: a.row",
  "...a, x, ...b, n: x - 3n", "stamp: x, ...b, ...a, row: b.row",
  "...a, ...rows, ...b", "...rows, ...b, ...a, ...rows",
  "stamp: x, ...a, ...rows, ...b, row: rows[0]",
]) {
  for (const effect of ["a.row.n += x;", "b.row = a.row;", "a.n = b.row.n;"]) {
    for (const update of ["merged.row.n += merged.n;", "merged.row = b.row;", "merged.n += a.n;"]) {
      modules.push(`export function inspect(x: bigint): bigint {
    const a = { n: x, row: { n: x + 1n }, old: 4n };
    const b = { row: { n: 2n * x }, other: 3n, n: x - 1n };
    const rows = [a.row, b.row];
    ${effect}
    const merged = { ${parts} };
    ${update}
    return merged.row === a.row ? a.row.n + merged.n : b.row.n - a.row.n;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
    }
  }
}

for (const parts of [
  "...a, ...b", "...b, ...a", "...a, ...a", "a[1], ...b, ...a",
  "...b, a[0], ...a, b[0]", "a[0], ...a, ...b, a[1]",
]) {
  for (const update of ["rows[0].n += x;", "rows[1] = b[0];", "rows[2].n -= rows[1].n;"]) {
    modules.push(`export function inspect(x: bigint): bigint {
    const a = [{ n: x }, { n: 2n * x }];
    const b = [{ n: x + 2n }];
    const rows = [${parts}];
    ${update}
    return rows[0] === b[0] ? rows[0].n : rows[1].n + rows[2].n;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
  }
}

// Capture a scalar and references in nested aggregates, then rebind the
// variable. A copied record and a direct reference have different effects.
for (const pattern of [
  "const { list: [first, , last] } = base;",
  "const [first, , last] = base.list;",
  "const { left: first, right: last } = { left: base.list[0], right: base.list[2] };",
  "const { list: [first, , last], ...other } = base;",
]) {
  for (const row of ["cursor", "{ ...cursor }", "{ n: cursor.n }"]) {
    for (const change of ["cursor = last;", "cursor = first;", "cursor = base.list[1];"]) {
      for (const write of ["record.row.n += x;", "cursor.n -= record.saved;"]) {
        modules.push(`export function inspect(x: bigint): bigint {
    const base = { list: [{ n: x }, { n: 2n * x }, { n: x + 4n }], tag: x };
    ${pattern}
    let cursor = first;
    cursor.n += 1n;
    const box = { records: [{ row: ${row}, saved: cursor.n }] };
    ${change}
    const { records: [record] } = box;
    ${write}
    return record.row === first ? first.n + cursor.n : last.n - record.saved;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
      }
    }
  }
}

// Capture all Object.assign sources before the first write to dst.
// Later arguments may depend on the value or identity being replaced.
for (const sources of [
  "{ link: graph.other }, graph.dst.link",
  "graph.dst.link, { link: graph.other }",
  "{ link: graph.other }, { n: graph.dst.link.n }",
  "{ n: x }, { n: graph.dst.n + 1n }",
  "{ link: { n: graph.other.n } }, graph.dst.link",
  "{ ...graph.dst, link: graph.other }, graph.dst.link, { n: old.n + graph.dst.n }",
  "{ n: old.n }, graph.dst, graph.other",
]) {
  for (const effect of ["graph.other.n += x;", "graph.dst.link = graph.other;", "old.n -= x;"]) {
    for (const update of ["old.n += x;", "graph.dst.link.n -= x;", "graph.dst.link = { n: old.n };"]) {
      modules.push(`export function inspect(x: bigint): bigint {
    const graph = { dst: { link: { n: x }, n: 2n * x }, other: { n: x + 1n } };
    const old = graph.dst.link;
    ${effect}
    Object.assign(graph.dst, ${sources});
    ${update}
    return graph.dst.link === old ? graph.dst.n + old.n : graph.dst.n - graph.other.n;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
    }
  }
}

for (const rhs of [
  "{ n: x }", "{ ...cursor }", "{ n: rows[1].n + cursor.n }", "{ ...rows[0], n: 3n * x }",
]) {
  for (const write of ["cursor = { ...rows[0] };", "cursor = rows[1];", "cursor.n += x;"]) {
    modules.push(`export function inspect(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    let cursor = rows[0];
    rows[0] = ${rhs};
    ${write}
    cursor.n -= 1n;
    return cursor === rows[0] ? cursor.n : rows[1].n - rows[0].n;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
  }
}

// An empty destination gains enumerable properties in first-creation
// order. Existing targets keep their identity and existing descriptors.
for (const sources of [
  "a, b", "b, a", "a, b, a", "a, a", "a, { n: b.n }",
  "a, { child: b.child, n: a.n }", "b, { tag: a.n }, a, b",
]) {
  for (const dst of ["{}", "a", "b"]) {
    for (const update of ["out.child.n += out.n;", "out.child = a.child;", "out.n -= b.n;"]) {
      modules.push(`export function inspect(x: bigint): bigint {
    const a = { n: x, child: { n: x + 1n }, tag: 3n };
    const b = { child: { n: 2n * x }, tag: 5n, n: 2n * x + 1n };
    const out = Object.assign(${dst}, ${sources});
    const before = Object.assign({}, out, { n: out.n + 1n });
    ${update}
    return out === a ? out.child.n + a.tag : b.child.n - before.n;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
    }
  }
}

for (const sources of [
  "meta, rows", "rows, meta", "meta, rows, rows", "rows, meta, other",
  "other, rows, meta", "meta, other, rows", "rows, { tag: x, extra: x + 1n }",
]) {
  for (const update of ["out[0].n += x;", "out[1] = rows[0];", "out.tag -= rows[1].n;"]) {
    modules.push(`export function inspect(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    const other = [{ n: x + 1n }];
    const meta = { tag: x - 1n };
    const out = Object.assign({}, ${sources});
    ${update}
    return out[0] === rows[0] ? out.tag + rows[0].n : other[0].n;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
  }
}

// Assignment patterns iterate over a live source. Compare assigning
// from that same array, from a snapshot, and from a separate array.
for (const rhs of ["rows", "[...rows]", "[rows[2], rows[0], rows[1]]"]) {
  for (const first of ["rows[0]", "rows[1]", "rows[2]", "box.left"]) {
    for (const second of ["rows[0]", "rows[1]", "rows[2]", "box.right"]) {
      modules.push(`export function inspect(x: bigint): bigint {
    const rows = [x, 2n * x, 3n * x];
    const box = { left: 0n, right: 0n };
    [${first}, ${second}, box.left] = ${rhs};
    return rows[0] + rows[1] - rows[2] + box.left - box.right;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
    }
  }
}

for (const target of ["data.a", "data.b", "data.c", "value"]) {
  for (const rhs of ["data", "{ ...data }"]) {
    for (const rest of ["tail", "holder.tail"]) {
      modules.push(`export function inspect(x: bigint): bigint {
    const data = { a: x, b: x + 1n, c: 3n * x };
    const holder = { tail: { b: 0n, c: 0n } };
    let tail = holder.tail;
    let value = 1n;
    ({ a: ${target}, ...${rest} } = ${rhs});
    return data.c + holder.tail.b - tail.c + value;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
    }
  }
}

for (const left of ["cursor", "rows[1]", "rows[2]"]) {
  for (const rest of ["tail", "box.tail"]) {
    for (const rhs of ["rows", "[...rows]"]) {
      modules.push(`export function inspect(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    const box = { tail: rows };
    let cursor = rows[2];
    let tail = rows;
    [${left}, ...${rest}] = ${rhs};
    ${rest}[0].n += cursor.n;
    return rows[0] === ${rest}[0] ? rows[0].n : rows[1].n - rows[2].n;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
    }
  }
}

function usesLocals(code) {
  return /^    (?:let |const [\[{]|\[|\([\[{])/m.test(code) || code.includes("...") || code.includes(" = Object.assign(") ||
    /^    (?:Object\.assign\([^;]*, |(?!const )[\w.[\]]+ = )[\[{]/m.test(code);
}

// Only probe a second copy of the emitted module. Save static roots before
// assignment, or save the lexical environment before return when
// the function uses local variables. No descriptor is rewritten.
function instrument(code, name) {
  const declarations = [...code.matchAll(/^[ \t]+(?:let|const) ([^=;\n]+) = [^;]+;/gm)];
  const end = declarations.at(-1);
  const dynamic = usesLocals(code);
  const offset = dynamic ? code.indexOf("    return ") : end.index + end[0].length;
  const bindings = declarations.flatMap(m => {
    // Fixed patterns have identifiers, aliases, nested bindings and rest.
    // A colon marks the preceding identifier as a property selector.
    const words = m[1].match(/\w+|:/g);
    return words.filter((word, i) => word !== ":" && words[i + 1] !== ":");
  }).join(", ");
  return "let __inspectBindings;\n" + code.slice(0, offset) +
    "\n    __inspectBindings(" + bindings + ");\n" + code.slice(offset) +
    "\nexport function observe(fn) { __inspectBindings = fn; } export { " + name + "_ensures as test };\n";
}

function observe(roots) {
  const ids = new Map();
  function visit(obj) {
    if (ids.has(obj)) return;
    ids.set(obj, "r" + ids.size);
    for (const key of Reflect.ownKeys(obj)) {
      const v = Object.getOwnPropertyDescriptor(obj, key).value;
      if (typeof v === "object") visit(v);
    }
  }
  for (const root of roots) if (typeof root === "object") visit(root);
  function value(v) {
    if (typeof v === "bigint") return "b" + v;
    if (typeof v === "number") return "n" + v;
    if (ids.has(v)) return ids.get(v);
    throw Error("Unexpected graph value.");
  }
  function row(obj) {
    const array = Array.isArray(obj);
    if (Object.getPrototypeOf(obj) !== (array ? Array.prototype : Object.prototype)) {
      throw Error("Unexpected prototype.");
    }
    const entries = Reflect.ownKeys(obj).map(key => {
      const d = Object.getOwnPropertyDescriptor(obj, key);
      const flags = (d.writable ? "w" : "-") + (d.enumerable ? "e" : "-") + (d.configurable ? "c" : "-");
      return [key, flags, value(d.value)].join(":");
    });
    return (array ? "A[" : "O[") + entries.join(",") + "]";
  }
  const snapshot = () => Array.from(ids.keys(), row).join("|");
  return { names: roots.map(value).join(","), before: snapshot(), snapshot };
}

const inputs = [-(2n ** 160n), -11n, -1n, 0n, 1n, 7n, 10n ** 30n, 2n ** 160n];
const dir = mkdtempSync(join(tmpdir(), "ts-verify-graph-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = modules.map((ts, i) => {
    const stem = join(dir, "graph" + i);
    writeFileSync(stem + ".ts", ts);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("GraphCases.lean", stems);
  const actual = [];
  for (const [i, stem] of stems.entries()) {
    const code = readFileSync(stem + ".mjs", "utf8");
    const name = code.match(/export function (\w+)\(/)[1];
    const original = await import(pathToFileURL(stem + ".mjs"));
    writeFileSync(stem + "-observed.mjs", instrument(code, name));
    const probe = await import(pathToFileURL(stem + "-observed.mjs"));
    let every = true;
    const lines = [];
    for (const x of inputs) {
      let state;
      probe.observe((...roots) => { state = observe(roots); });
      const value = original[name](x);
      if (value !== probe[name](x)) throw Error("Probe altered the result.");
      const holds = probe.test(x, value);
      every &&= holds;
      const before = usesLocals(code) ? "locals" : state.before;
      lines.push([stem, x, value, holds, state.names, before, state.snapshot()].join(" "));
    }
    if (i < fixtures.length && fixtures[i][2] !== every) throw Error("Unexpected graph verdict.");
    actual.push(stem + " verify " + every, ...lines);
  }
  compare(actual, modeled, "object graph observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
