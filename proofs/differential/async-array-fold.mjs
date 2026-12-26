import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { promiseHooks } from "node:v8";
import { compare, runLean } from "./runner.mjs";
import { compile, inputs } from "./iteration-observer.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

const weighted = `export async function arrayFold(xs: readonly bigint[], scale: bigint): Promise<bigint> {
    let total: bigint = scale;
    for await (const x of xs) {
        total = total + x * scale;
    }
    return total;
}

function arrayFold_ensures(xs: readonly bigint[], factor: bigint, result: bigint): boolean {
    return result === xs.reduce((a, v) => factor * v + a, factor);
}`;
const wrong = `export async function arrayFoldBroken(xs: readonly bigint[]): Promise<bigint> {
    let sum = 0n;
    for await (const item of xs) {
        sum = 2n * sum + item;
    }
    return sum;
}

function arrayFoldBroken_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((a, x) => a + x, 0n);
}`;
const programs = [
  [weighted, "arrayFold"],
  [wrong, "arrayFoldBroken"],
  [weighted.replace("total + x * scale", "x < scale ? total + x : total - x")
    .replace("factor * v + a", "v < factor ? a + v : a - v")],
  [weighted.replace("= scale;", "= scale + 1n;")],
  [wrong.replace("2n * sum + item", "sum + item * item").replace("a + x", "a + x * x")],
];
const large = 2n ** 128n + 1n;
const samples = [[], [0n], [1n], [-2n], [1n, 1n], [1n, -2n], [-3n, 0n, 4n],
  [large, -large, 3n, large], Array.from({ length: 13 }, (_, i) => BigInt(i))];

// Execute each example both on an untouched dense array and on a copy
// with a wrapper that delegates to the built-in iterator for each pull.
// The original run and the instrumented run must settle identically.
async function observe(use, check, xs, captured, trace) {
  const values = xs.slice();
  let pulls = 0;
  let item;
  if (trace) {
    Object.defineProperty(values, Symbol.iterator, {
      value() {
        if (this !== values || arguments.length || pulls) throw Error("Unexpected acquisition");
        const iterator = Array.prototype[Symbol.iterator].call(this);
        const wrapper = {
          next() {
            if (this !== wrapper || arguments.length || pulls > values.length) throw Error("Unexpected next");
            const result = iterator.next();
            item = result.done ? "D" : result.value;
            pulls++;
            return result;
          }
        };
        return wrapper;
      }
    });
  }
  Object.freeze(values);
  const settled = new Set();
  const stop = promiseHooks.createHook({ settled(p) { settled.add(p); } });
  const phases = [], observations = [];
  const expected = 2 * (values.length + 1);
  let outer, done = false;
  function mark() {
    if (done || phases.length > expected + 1) return;
    const phase = settled.has(outer) ? "S" : "P";
    phases.push(phase);
    if (trace) observations.push([phase, pulls, item].join(":"));
    queueMicrotask(mark);
  }
  queueMicrotask(mark);
  try {
    outer = use(values, ...captured);
    const y = await outer;
    const ok = check(values, ...captured, y);
    if (typeof y !== "bigint" || typeof ok !== "boolean") throw Error("Invalid result");
    if (phases.join("") !== "P".repeat(expected) + "S") throw Error("Unexpected settlement " + phases);
    return [[y, ok, phases.length - 1].join(" "), observations.join("|")];
  } finally {
    stop();
    done = true;
  }
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-async-array-"));
try {
  const files = compile(dir, programs);
  const modeled = runLean("AsyncArrayFoldCases.lean", files);
  const actual = [];
  for (const [i, stem] of files.entries()) {
    const js = readFileSync(stem + ".js", "utf8");
    const name = js.includes("function arrayFoldBroken(") ? "arrayFoldBroken" : "arrayFold";
    writeFileSync(stem + ".mjs", js + "\nexport { " + name + " as use, " + name + "_ensures as check };\n");
    const { use, check } = await import(pathToFileURL(stem + ".mjs"));
    for (const [j, xs] of samples.entries()) {
      for (const c of use.length === 2 ? inputs : [0n]) {
        const captured = use.length === 2 ? [c] : [];
        const [plain] = await observe(use, check, xs, captured, false);
        const [result, trace] = await observe(use, check, xs, captured, true);
        if (plain !== result) throw Error("Instrumented result differs");
        actual.push([i, j, c, result, trace].join(" "));
      }
    }
  }
  compare(actual, modeled, "for-await array reductions, iterator results, queue turns and contracts");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
