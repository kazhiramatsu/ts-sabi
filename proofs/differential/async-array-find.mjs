import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { promiseHooks } from "node:v8";
import { runLean } from "./runner.mjs";
import { compile } from "./iteration-observer.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

const programs = [
  [`export async function arrayFind(xs: readonly bigint[], limit: bigint): Promise<bigint> {
    for await (const x of xs) {
        if (x > limit) {
            return x;
        }
    }
    return limit;
}

function arrayFind_ensures(xs: readonly bigint[], cutoff: bigint, result: bigint): boolean {
    return result === (xs.find(value => value >= cutoff + 1n) ?? cutoff);
}`, "arrayFind"],
  [`export async function arrayBreak(xs: readonly bigint[]): Promise<bigint> {
    let found: bigint = -1n;
    for await (const item of xs) {
        if (item * item >= 25n) {
            found = item;
            break;
        }
    }
    return found;
}

function arrayBreak_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === (xs.find(x => x * x > 24n) ?? -1n);
}`, "arrayBreak"],
  [`export async function arrayFindBroken(xs: readonly bigint[]): Promise<bigint> {
    for await (const x of xs) {
        if (x > 0n) {
            return x;
        }
    }
    return 0n;
}

function arrayFindBroken_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === (xs.find(x => x >= 0n) ?? 0n);
}`, "arrayFindBroken"],
];
const kinds = ["absent", "missing", "success", "unfinished", "getThrows", "nonCallable",
  "callThrows", "primitive", "doneThrows", "valueThrows", "valueRejects"];
const large = 2n ** 128n + 1n;
const samples = [[], [0n], [1n], [0n, 1n], [2n, -3n, 7n], [0n, 0n, 0n, -5n],
  [-large, 0n, large], [-4n, -2n, -1n, 0n, 1n, 2n, 4n, 5n, 7n, 9n]];

function caseName(i, j, c, kind) {
  return "program-" + i + "-sample-" + j + "-capture-" + c + "-" + kind;
}

// Node v25.2.1 omitted the await after a synchronous return getter
// threw. Pin each input and the number of pulls before that throw.
// The full paired rows include the phase and call trace of every turn.
const known = [
  [0, 1, -large, 1], [0, 2, -large, 1], [0, 2, 0n, 1],
  [0, 3, -large, 1], [0, 3, 0n, 2], [0, 4, -large, 1],
  [0, 4, 0n, 1], [0, 4, 5n, 3], [0, 5, -large, 1],
  [0, 6, -large, 2], [0, 6, 0n, 3], [0, 6, 5n, 3],
  [0, 7, -large, 1], [0, 7, 0n, 5], [0, 7, 5n, 9],
  [1, 4, 0n, 3], [1, 5, 0n, 4], [1, 6, 0n, 1], [1, 7, 0n, 8],
  [2, 2, 0n, 1], [2, 3, 0n, 2], [2, 4, 0n, 1], [2, 6, 0n, 3], [2, 7, 0n, 5]
].map(([i, j, c, count]) => {
  const name = caseName(i, j, c, "getThrows");
  const label = name + " throw(22) - ";
  const trace = [];
  for (let n = 1; n <= count; n++) {
    const tick = "P:A" + "N".repeat(n);
    trace.push(tick, tick);
  }
  const close = "A" + "N".repeat(count) + "G";
  const lean = label + (2 * count + 1) + " " + [...trace, "P:" + close, "S:" + close].join("|");
  const node = label + (2 * count) + " " + [...trace, "S:" + close].join("|");
  return { name, lean, node };
});

// Only the original dense arrays belong to the source contract. On
// fresh copies, delegate next to the native array iterator and supply
// observable close behavior for comparison with the custom Lean model.
function instrument(values, kind, events) {
  Object.defineProperty(values, Symbol.iterator, {
    value() {
      if (this !== values || arguments.length || events.length) throw Error("Invalid acquisition");
      events.push("A");
      const native = Array.prototype[Symbol.iterator].call(this);
      const iterator = {
        next() {
          if (this !== iterator || arguments.length) throw Error("Invalid next");
          events.push("N");
          return native.next();
        }
      };
      if (kind !== "absent") Object.defineProperty(iterator, "return", {
        get() {
          if (this !== iterator || arguments.length) throw Error("Invalid return getter");
          events.push("G");
          if (kind === "missing") return undefined;
          if (kind === "getThrows") throw 22n;
          if (kind === "nonCallable") return 0n;
          return function() {
            if (this !== iterator || arguments.length) throw Error("Invalid return call");
            events.push("R");
            if (kind === "callThrows") throw 23n;
            if (kind === "primitive") return 0n;
            const result = {
              get done() {
                if (this !== result || arguments.length) throw Error("Invalid done getter");
                events.push("D");
                if (kind === "doneThrows") throw 25n;
                return kind !== "unfinished";
              },
              get value() {
                if (this !== result || arguments.length) throw Error("Invalid value getter");
                events.push("V");
                if (kind === "valueThrows") throw 26n;
                if (kind === "valueRejects") return Promise.reject(27n);
                return 9n;
              }
            };
            return result;
          };
        }
      });
      return iterator;
    }
  });
}

async function observe(use, check, xs, captured, kind) {
  const values = xs.slice();
  const events = [], trace = [];
  if (kind) instrument(values, kind, events);
  Object.freeze(values);
  const settled = new Set();
  const stop = promiseHooks.createHook({ settled(p) { settled.add(p); } });
  let outer, done = false;
  function mark() {
    if (done || trace.length > 2 * (values.length + 2)) return;
    trace.push((settled.has(outer) ? "S:" : "P:") + events.join(""));
    queueMicrotask(mark);
  }
  queueMicrotask(mark);
  let result, y, failed = false;
  try {
    outer = use(values, ...captured);
    y = await outer;
  } catch (reason) {
    failed = true;
    if (typeof reason === "bigint") result = "throw(" + reason + ") -";
    else if (reason instanceof TypeError) result = "TypeError -";
    else throw reason;
  } finally {
    stop();
    done = true;
  }
  if (!failed) {
    if (typeof y !== "bigint") throw Error("Expected bigint result");
    result = "ok(" + y + ") " + check(values, ...captured, y);
  }
  if (!trace.at(-1)?.startsWith("S:")) throw Error("Missed settlement");
  return [result + " " + (trace.length - 1), trace.join("|")];
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-async-array-find-"));
try {
  const files = compile(dir, programs);
  const modeled = runLean("AsyncArrayFindCases.lean", files);
  const actual = [];
  for (const [i, stem] of files.entries()) {
    const js = readFileSync(stem + ".js", "utf8");
    const name = programs[i][1];
    writeFileSync(stem + ".mjs", js + "\nexport { " + name + " as use, " + name + "_ensures as check };\n");
    const { use, check } = await import(pathToFileURL(stem + ".mjs"));
    for (const [j, xs] of samples.entries()) {
      for (const c of use.length === 2 ? [-large, 0n, 5n, large] : [0n]) {
        const captured = use.length === 2 ? [c] : [];
        const [original] = await observe(use, check, xs, captured);
        for (const kind of kinds) {
          const [result, trace] = await observe(use, check, xs, captured, kind);
          if (kind === "absent" && original !== result) throw Error("Instrumented result differs");
          actual.push([caseName(i, j, c, kind), result, trace].join(" "));
        }
      }
    }
  }
  if (actual.length !== 528 || modeled.length !== actual.length) throw Error("Unexpected case count");
  const differences = actual.map((node, i) => ({ name: node.split(" ", 1)[0], lean: modeled[i], node }))
    .filter(row => row.lean !== row.node);
  const unexpected = differences.filter(row => !known.some(k =>
    k.name === row.name && k.lean === row.lean && k.node === row.node));
  console.log(JSON.stringify({
    nodeVersion: process.version, total: actual.length, matched: actual.length - differences.length,
    differences, known, unexpected,
  }));
  if (unexpected.length) process.exitCode = 1;
} finally {
  rmSync(dir, { recursive: true, force: true });
}
