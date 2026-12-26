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
  ["graphRange", `export function rotate(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }, { n: 4n * x }];
    const first = rows[0];
    const out = rows.copyWithin(1, 0, 3).reverse();
    out[1].n += first.n;
    return out === rows ? rows[0].n + rows[1].n + rows[2].n + rows[3].n : 0n;
}

function rotate_ensures(x: bigint, result: bigint): boolean {
    return result === 8n * x;
}
`, true],
  ["graphRangeFill", `export function fill(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    const out = rows.reverse().fill({ n: rows[0].n + 1n }, 1);
    out[1].n += x;
    return out[1] === rows[2] ? out[0].n + rows[2].n : 0n;
}

function fill_ensures(x: bigint, result: bigint): boolean {
    return result === 7n * x + 1n;
}
`, true],
  ["graphRangeNegative", `export function clip(x: bigint): bigint {
    const values = [x, 2n * x, 3n * x, 4n * x];
    const copy = [...values].copyWithin(-4, -2).fill(1n, -1);
    return copy !== values ? copy[0] + copy[1] + copy[3] + values[3] : 0n;
}

function clip_ensures(x: bigint, result: bigint): boolean {
    return result === 11n * x + 1n;
}
`, true],
  ["graphRangeFault", `export function move(x: bigint): bigint {
    const values = [x, 2n * x, 3n * x, 4n * x];
    values.copyWithin(1, 0, 3);
    return values[3];
}

function move_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
`, false],
  ["graphRangeFillFault", `export function repeat(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    const out = rows.fill(rows[0]);
    out[2].n += x;
    return rows[1].n;
}

function repeat_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
`, false],
  ["graphArrayCopy", `export function view(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    const copy = rows.toReversed().slice(0, 2);
    copy[0].n += x;
    copy[1] = rows[0];
    return copy !== rows ? rows[2].n + rows[1].n : 0n;
}

function view_ensures(x: bigint, result: bigint): boolean {
    return result === 6n * x;
}
`, true],
  ["graphArrayWith", `export function replaceLast(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    const copy = rows.with(-1, rows[0]);
    copy[1].n += x;
    return copy[0] === copy[1] ? rows[0].n + rows[1].n : 0n;
}

function replaceLast_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x;
}
`, true],
  ["graphArrayChain", `export function sequence(x: bigint): bigint {
    const values = [x, 2n * x, 3n * x, 4n * x];
    const current = values.reverse().slice(-3).copyWithin(1, 0, 2).with(-1, values[0]).reverse();
    return current[0] + current[1] + values[3];
}

function sequence_ensures(x: bigint, result: bigint): boolean {
    return result === 8n * x;
}
`, true],
  ["graphArrayCopyFault", `export function shallow(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    const copy = rows.toReversed();
    copy[0].n += x;
    return rows[1].n;
}

function shallow_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
`, false],
  ["graphJoin", `export function append(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    const copy = rows.concat(rows, { n: x + 1n });
    copy[2].n += copy[4].n;
    copy[1] = copy[0];
    return copy[0] === rows[0] ? rows[0].n + rows[1].n + copy[4].n : 0n;
}

function append_ensures(x: bigint, result: bigint): boolean {
    return result === 5n * x + 2n;
}
`, true],
  ["graphJoinFlat", `export function flatten(x: bigint): bigint {
    const first = { n: x };
    const second = { n: 2n * x };
    const layers = [[[first]], [[second], [first]]];
    const rows = layers.flat(2);
    rows[2].n += rows[1].n;
    return rows[0] === rows[2] ? first.n + second.n : 0n;
}

function flatten_ensures(x: bigint, result: bigint): boolean {
    return result === 5n * x;
}
`, true],
  ["graphJoinZero", `export function copyOuter(x: bigint): bigint {
    const groups = [[x, 2n * x], [3n * x]];
    const copy = groups.flat(0);
    copy[0][0] += x;
    copy[1] = copy[0];
    return groups[0][0] + groups[1][0];
}

function copyOuter_ensures(x: bigint, result: bigint): boolean {
    return result === 5n * x;
}
`, true],
  ["graphJoinChain", `export function flattenTail(x: bigint): bigint {
    const nested = [[x, 2n * x], [3n * x]];
    const result = nested.concat([[4n * x]]).flat().toReversed().slice(1);
    return result[0] + result[1] + result[2];
}

function flattenTail_ensures(x: bigint, result: bigint): boolean {
    return result === 6n * x;
}
`, true],
  ["graphJoinFault", `export function repeated(x: bigint): bigint {
    const rows = [{ n: x }];
    const copy = rows.concat(rows);
    copy[1].n += x;
    return rows[0].n;
}

function repeated_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
`, false],
  ["graphPatch", `export function insertRows(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    const copy = rows.toSpliced(1, 1, rows[0], { n: x + 1n });
    copy[1].n += copy[2].n;
    copy[3] = copy[0];
    return copy[0] === rows[0] ? rows[0].n + rows[1].n + rows[2].n : 0n;
}

function insertRows_ensures(x: bigint, result: bigint): boolean {
    return result === 7n * x + 1n;
}
`, true],
  ["graphPatchMutating", `export function exchange(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    const middle = rows[1];
    const removed = rows.splice(-2, 2, rows[2], rows[0]);
    removed[0].n += rows[1].n;
    removed[1].n += rows[2].n;
    return removed[0] === middle ? middle.n + rows[1].n + rows[2].n : 0n;
}

function exchange_ensures(x: bigint, result: bigint): boolean {
    return result === 10n * x;
}
`, true],
  ["graphPatchChain", `export function replaceTail(x: bigint): bigint {
    const values = [x, 2n * x, 3n * x];
    const out = values.reverse().splice(1, 9, values[2], values[1]).toSpliced(-1, 0, x + 1n).toReversed();
    return out[0] + out[1] + out[2] + values[0] + values[1];
}

function replaceTail_ensures(x: bigint, result: bigint): boolean {
    return result === 8n * x + 1n;
}
`, true],
  ["graphPatchFault", `export function retain(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    const copy = rows.toSpliced(1);
    copy[0].n += x;
    return rows[0].n;
}

function retain_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
`, false],
  ["graphMap", `export function prices(x: bigint): bigint {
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
`, true],
  ["graphMapAlias", `export function select(x: bigint): bigint {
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
`, true],
  ["graphMapFlat", `export function collectItems(x: bigint): bigint {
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
`, true],
  ["graphMapChain", `export function expandValues(x: bigint): bigint {
    const values = [x, x + 1n];
    const out = values.flatMap(v => [v, 2n * v]).reverse().map(x => x + 1n);
    return out[0] + out[1] + out[2] + out[3] + x;
}

function expandValues_ensures(x: bigint, result: bigint): boolean {
    return result === 7n * x + 7n;
}
`, true],
  ["graphMapFault", `export function duplicate(x: bigint): bigint {
    const rows = [{ n: x }];
    const copies = rows.flatMap(row => [row, row]);
    copies[1].n += x;
    return copies[0].n;
}

function duplicate_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
`, false],
  ["graphEach", `export function accrue(x: bigint): bigint {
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
`, true],
  ["graphEachLive", `export function visitLive(x: bigint): bigint {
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
`, true],
  ["graphEachRedirect", `export function redirect(x: bigint): bigint {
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
`, true],
  ["graphEachChain", `export function sumCopies(x: bigint): bigint {
    const values = [x, x + 1n];
    let total = 0n;
    values.flatMap(v => [v, 2n * v]).forEach(v => total += v);
    return total;
}

function sumCopies_ensures(x: bigint, result: bigint): boolean {
    return result === 6n * x + 3n;
}
`, true],
  ["graphEachFault", `export function sumLive(x: bigint): bigint {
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
`, false],
  ["graphFold", `export function total(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x + 1n }, { n: 3n * x }];
    return rows.map(row => row.n).reduce((sum: bigint, value: bigint): bigint => sum + value, x);
}

function total_ensures(x: bigint, result: bigint): boolean {
    return result === 7n * x + 1n;
}
`, true],
  ["graphFoldRight", `export function directions(x: bigint): bigint {
    const values = [x, 2n * x, 4n * x];
    const left = values.reduce((a, b) => a - b);
    const right = values.reduceRight((a, b) => a - b);
    return right - left;
}

function directions_ensures(x: bigint, result: bigint): boolean {
    return result === 6n * x;
}
`, true],
  ["graphFoldAlias", `export function selectRef(x: bigint): bigint {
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
`, true],
  ["graphFoldEmpty", `export function emptySeed(x: bigint): bigint {
    const values = [x, 2n * x];
    return values.slice(2).reduceRight((acc, v) => acc + v, x + 1n);
}

function emptySeed_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}
`, true],
  ["graphFoldFault", `export function weighted(x: bigint): bigint {
    const values = [x, 2n * x, 3n * x];
    return values.reduceRight((acc, v) => 2n * acc + v);
}

function weighted_ensures(x: bigint, result: bigint): boolean {
    return result === 11n * x;
}
`, false],
  ["graphFilter", `export function retained(x: bigint): bigint {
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
`, true],
  ["graphFilterNumbers", `export function above(x: bigint): bigint {
    const values = [x - 1n, x, x + 1n, x + 2n];
    return values.filter((v: bigint): boolean => v > x).reduce((sum, v) => sum + v, 0n);
}

function above_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x + 3n;
}
`, true],
  ["graphFilterChain", `export function selectedSum(x: bigint): bigint {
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
`, true],
  ["graphFilterEach", `export function repeatedUpdate(x: bigint): bigint {
    const first = { n: x };
    const rows = [first, { n: x + 1n }, first];
    rows.filter(row => row.n === x).forEach(row => row.n += x);
    return first.n;
}

function repeatedUpdate_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x;
}
`, true],
  ["graphFilterFault", `export function identicalFields(x: bigint): bigint {
    const left = { n: x };
    const right = { n: x };
    const rows = [left, right];
    rows.filter(row => row === left).forEach(row => row.n += x);
    return right.n;
}

function identicalFields_ensures(x: bigint, result: bigint): boolean {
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

// Dense range methods operate on the live receiver. A fill argument
// can observe an earlier call and one object value can fill many slots.
for (const chain of [
  "reverse()", "copyWithin(1, 0, 3)", "copyWithin(0, 1)", "copyWithin(-2, 0, 2)",
  "copyWithin(-4, -2)", "copyWithin(2, 2)", "copyWithin(3, 2, 1)",
  "copyWithin(4294967295, -4294967295)", "copyWithin(-0, -2, 4294967295)",
  "fill(rows[0])", "fill(rows[3], 0, -1)", "fill(rows[1], -2, -3)",
  "fill({ n: rows[0].n + 1n }, 1)", "reverse().fill(rows[0], 1, 3)",
  "fill(rows[1], 2).reverse().copyWithin(1, 0, -1)",
]) {
  for (const base of ["rows", "alias", "[...rows]"]) {
    for (const effect of ["out[1].n += rows[0].n;", "first.n += x;", "out[2] = first;"]) {
      modules.push(`export function inspect(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: x + 1n }, { n: 5n }];
    const first = rows[0];
    const alias = rows;
    const out = ${base}.${chain};
    ${effect}
    return out === rows ? out[0].n + rows[3].n : out[2].n - rows[0].n;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
    }
  }
}

for (const values of ["x", "x, 2n * x", "x, 2n * x, 3n * x", "x, 2n * x, 3n * x, 5n"]) {
  for (const action of ["reverse()", "fill(x + 1n, -3, 2)", "copyWithin(1, 0, 3)", "reverse().fill(-x, 1)"]) {
    modules.push(`export function inspect(x: bigint): bigint {
    const input = { values: [${values}] };
    input.values.${action};
    return input.values[0];
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
  }
}

// A copying step changes the active receiver without cloning elements.
for (const chain of [
  "toReversed()", "slice()", "slice(-3, -1)", "slice(-4294967295, 4294967295)",
  "with(1, rows[0])", "with(-4, rows[3])", "with(-1, { n: x + 1n })", "with(-0, rows[1])",
  "reverse().toReversed().fill(rows[1], 0, 2)", "toReversed().slice(0, 2).copyWithin(1, 0)",
  "slice(1).reverse().with(-1, rows[2])", "with(0, rows[2]).slice(1).reverse()",
]) {
  for (const effect of ["out[0].n += x;", "out[1] = rows[0];", "first.n += x;"]) {
    modules.push(`export function inspect(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: x + 1n }, { n: 5n }];
    const first = rows[0];
    const out = rows.${chain};
    ${effect}
    return out[0] === first ? rows[0].n + out[1].n : rows[3].n - out[0].n;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
  }
}

for (const chain of ["slice(1, 0)", "slice(4)", "slice(-1, -2)", "slice(1).slice(2)", "toReversed().slice(3)"]) {
  modules.push(`export function inspect(x: bigint): bigint {
    const values = [x, 2n * x, 3n * x];
    const empty = values.${chain}.reverse();
    return empty !== values ? values[0] : 0n;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
}

// Concat expands only array operands. Every additional flat level
// reaches one more layer while preserving the leaf identities.
for (const args of [
  "", "rows", "other", "other, rows", "rows[0], other, rows[0]", "other, other",
  "{ n: x + 3n }, [rows[1], rows[0]]", "[], rows, []", "[other[0]], rows[0]",
]) {
  for (const suffix of ["", ".reverse()", ".toReversed().slice(0, 2)"]) {
    for (const effect of ["out[0].n += x;", "out[1] = first;"]) {
      modules.push(`export function inspect(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    const first = rows[0];
    const other = [{ n: x + 1n }];
    const out = rows.concat(${args})${suffix};
    ${effect}
    return out[1] === rows[0] ? out[0].n + first.n : rows[1].n - other[0].n;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
    }
  }
}

for (const chain of [
  "flat(2)", "flat().flat()", "flat(3)", "toReversed().flat(2)", "flat(0).flat(2)",
  "flat(1).reverse().flat()", "concat(groups).flat(2)", "flat(2).copyWithin(1, 0)",
]) {
  for (const effect of ["out[0].n += x;", "out[1] = first;", "second.n -= first.n;"]) {
    modules.push(`export function inspect(x: bigint): bigint {
    const first = { n: x };
    const second = { n: 2n * x + 1n };
    const groups = [[[first]], [[second], [first]]];
    const out = groups.${chain};
    ${effect}
    return out[0] === out[2] ? first.n : out[1].n - second.n;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
  }
}

// Splice returns the deleted portion while toSpliced keeps the rest.
// Both operations capture each argument before any receiver write.
for (const chain of [
  "splice(0, 1, rows[1])", "splice(-2, 2, rows[2], rows[1])",
  "splice(-9, 9, rows[2], { n: x + 1n }, rows[0])", "splice(2, 9, first)",
  "reverse().splice(0, 2, rows[1], rows[0])", "splice(0, 2, first, first).reverse()",
  "toSpliced(0, 0)", "toSpliced(-1)", "toSpliced(1)", "toSpliced(3)",
  "toSpliced(1, 1)", "toSpliced(-2, 2, first)", "toSpliced(1, -2, first)",
  "toSpliced(-9, 4, rows[1])", "toSpliced(9, 0, first, first)",
  "toSpliced(0, 1, { n: x + 2n }).toReversed()", "toSpliced(1, 1).concat(rows)",
  "toSpliced(1, 0, rows[2]).splice(1, 2, rows[0], first)",
]) {
  for (const effect of ["out[0].n += x;", "out[0] = first;", "rows[0].n -= out[0].n;"]) {
    modules.push(`export function inspect(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x + 1n }];
    const first = rows[0];
    const out = rows.${chain};
    ${effect}
    return out[0] === rows[0] ? first.n + rows[1].n : rows[2].n - out[0].n;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
  }
}

for (const chain of [
  "splice(3)", "splice(0, 0)", "splice(-1, -1)", "toSpliced(0)", "toSpliced(-9, 9)",
  "toSpliced(1).toSpliced(0)", "splice(1, 1, x).toSpliced(0)",
]) {
  modules.push(`export function inspect(x: bigint): bigint {
    const rows = [x, 2n * x, 3n * x];
    const out = rows.${chain}.reverse();
    return out !== rows ? rows[1] : 0n;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
}

// Callback slots are lexical, even when they shadow the input.
// The mapped array is new. A reference returned by a callback is shared.
for (const chain of [
  "map(row => row)", "map(() => first)", "map(x => x)", "map(first => first)",
  "map(row => row === first ? second : row)", "map((row) => row !== second ? first : second)",
  "flatMap(row => row)", "flatMap(row => [row])", "flatMap(row => [row, first])",
  "flatMap(row => [first, row, row]).reverse()", "map(row => row).toReversed()",
  "flatMap(() => rows)", "map(() => rows).flat()", "map(row => row).map(() => second)",
  "toReversed().map(row => row).slice(1)", "flatMap(row => [row, row]).map(v => v)",
]) {
  for (const effect of ["out[0].n += x;", "out[1] = first;", "second.n += out[0].n;"]) {
    modules.push(`export function inspect(x: bigint): bigint {
    const first = { n: x };
    const second = { n: 2n * x + 1n };
    const rows = [first, second, first];
    const out = rows.${chain};
    ${effect}
    return out[1] === rows[0] ? first.n + out[0].n : rows[1].n - out[1].n;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
  }
}

for (const chain of [
  "map(v => v + offset)", "map((v: bigint) => offset - v)",
  "map((v: bigint): bigint => 3n * v - x)", "flatMap(v => [offset, v])",
  "flatMap(v => [v + offset, v - x]).map(x => x + 1n)", "flatMap(v => 2n * v)",
  "map(offset => offset - x).reverse()", "flatMap(() => [x, offset])",
]) {
  for (const effect of ["offset += x;", "offset = 3n;", "offset -= 1n;"]) {
    modules.push(`export function inspect(x: bigint): bigint {
    const rows = [x, 2n * x, 3n * x + 1n];
    let offset = x + 1n;
    ${effect}
    const out = rows.${chain};
    offset += x;
    return out[0] - out[1] + out[2] + offset;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
  }
}

for (const chain of [
  "flatMap(g => g.items)", "map(g => g.items).flat()", "flatMap(g => [g.items]).flat()",
  "flatMap(g => g.items).toReversed()", "flatMap(g => g.items).flatMap(row => [row, row])",
]) {
  modules.push(`export function inspect(x: bigint): bigint {
    const first = { n: x };
    const second = { n: 2n * x };
    const groups = [{ items: [first] }, { items: [] }, { items: [second, first] }];
    const out = groups.${chain};
    out[0].n -= out[1].n;
    return out[2].n + second.n;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
}

// The callback reads the current element, even if an earlier visit
// changed it. Assignment to the parameter itself remains local.
for (const receiver of ["rows", "rows.reverse()", "rows.toReversed()", "rows.map(v => v)"]) {
  for (const body of [
    "v => total += v", "v => { v += x; total += v; }",
    "v => { rows[1] += v; total += v; }", "v => { total += v; rows[2] -= total; }",
    "x => { total += x; x += total; }", "total => { total += x; rows[1] = total; }",
    "() => { total += rows[0]; rows[0] += x; }", "(v: bigint) => { v = x; total += v; }",
  ]) {
    modules.push(`export function inspect(x: bigint): bigint {
    const rows = [x, 2n * x, 3n * x + 1n];
    let total = x;
    ${receiver}.forEach(${body});
    return total + rows[0] - rows[1] + rows[2];
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
  }
}

for (const receiver of ["rows", "rows.slice()", "rows.flatMap(v => [v, v])"]) {
  for (const body of [
    "v => v.n += x", "v => { total += v.n; v.n += x; }",
    "v => { rows[1] = v; total += v.n; }", "v => { rows = other; total += v.n; rows[0].n += x; }",
    "v => { v = first; v.n -= x; }", "v => { v.n += total; total -= v.n; }",
  ]) {
    modules.push(`export function inspect(x: bigint): bigint {
    const first = { n: x };
    const second = { n: 2n * x + 1n };
    const other = [second];
    let rows = [first, second, first];
    let total = 0n;
    ${receiver}.forEach(${body});
    return total + first.n + second.n;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
  }
}

// The unseeded accumulator starts at the first visited element.
// Dot products would be nonlinear, so use non-commuting affine steps.
for (const direction of ["reduce", "reduceRight"]) {
  for (const source of ["rows", "rows.reverse()", "rows.map(v => v + 1n)"]) {
    for (const args of [
      "(a, b) => 2n * a + b", "(a, b) => a - b", "(a, b) => b - a, x",
      "(a, b) => a + b + x, 0n", "(x, b) => x - 3n * b, rows[0]",
      "(a: bigint, x: bigint): bigint => 2n * x - a, 7n",
    ]) {
      modules.push(`export function inspect(x: bigint): bigint {
    const rows = [x, 2n * x, 3n * x + 1n];
    return ${source}.${direction}(${args});
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
    }
  }
  for (const args of [
    "(a, b) => a", "(a, b) => b", "(a, b) => a === first ? b : a",
    "(a, b) => b !== first ? a : b, second", "(a, b) => a, { n: x + 1n }",
  ]) {
    modules.push(`export function inspect(x: bigint): bigint {
    const first = { n: x };
    const second = { n: 2n * x + 1n };
    const rows = [first, second, first];
    const chosen = rows.${direction}(${args});
    chosen.n += x;
    return chosen === rows[0] ? first.n + second.n : chosen.n - second.n;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
  }
}

// Filtering preserves duplicate identities and order. Every numeric
// offset is relative to x so each predicate is stable across inputs.
for (const predicate of [
  "v => v < x", "v => v <= x", "v => v === x", "v => v !== x",
  "v => v > x", "v => v >= x", "v => v > x + 9n", "v => v < x + 9n",
  "(v: bigint): boolean => v - 1n === x", "v => v + 1n !== x",
]) {
  for (const suffix of ["", ".reverse()", ".map(v => v - 1n)"]) {
    modules.push(`export function inspect(x: bigint): bigint {
    const rows = [x - 1n, x, x + 1n, x];
    const out = rows.filter(${predicate})${suffix};
    return out.reduce((a, v) => 2n * a + v, 0n);
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
  }
}

for (const predicate of [
  "v => v === first", "v => v !== first", "v => v === second",
  "v => v.n === first.n", "v => v.n !== second.n", "v => v.n >= x", "v => v.n < x",
]) {
  for (const suffix of ["", ".reverse()", ".flatMap(v => [v, v])"]) {
    modules.push(`export function inspect(x: bigint): bigint {
    const first = { n: x };
    const second = { n: x };
    const rows = [first, second, first, { n: x + 1n }];
    const out = rows.filter(${predicate})${suffix};
    out.forEach(v => v.n += x);
    return first.n - second.n + rows[3].n;
}
function inspect_ensures(x: bigint, result: bigint): boolean {
    return ${specs[modules.length % specs.length]};
}
`);
  }
}

function usesLocals(code) {
  return /^    (?:let |const [\[{]|\[|\([\[{])/m.test(code) || code.includes("...") || code.includes(" = Object.assign(") ||
    /\.(?:reverse|copyWithin|fill|toReversed|slice|with|concat|flat|splice|toSpliced|map|flatMap|forEach|reduce|reduceRight|filter)\(/.test(code) ||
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
  for (let n = 0; n < 6; n++) {
    for (let pos = -7; pos <= 7; pos++) {
      const source = Array.from({ length: n }, (_, i) => BigInt(i));
      let result;
      try {
        const copy = source.with(pos, 99n);
        if (copy === source) throw Error("with returned the original array.");
        result = observe([copy]).snapshot();
      } catch (error) {
        if (!(error instanceof RangeError)) throw error;
        result = "RangeError";
      }
      actual.push(["with", n, pos, observe([source]).snapshot(), result].join(" "));
    }
  }
  for (const right of [false, true]) {
    for (const seeded of [false, true]) {
      for (let n = 0; n < 5; n++) {
        const source = Array.from({ length: n }, (_, i) => BigInt(i + 1));
        const method = right ? "reduceRight" : "reduce";
        const step = (acc, value) => 2n * acc + value;
        let result;
        try {
          result = seeded ? source[method](step, 7n) : source[method](step);
        } catch (error) {
          if (!(error instanceof TypeError)) throw error;
          result = "TypeError";
        }
        actual.push(["fold", right, seeded, n, result, observe([source]).snapshot()].join(" "));
      }
    }
  }
  compare(actual, modeled, "object graph observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
