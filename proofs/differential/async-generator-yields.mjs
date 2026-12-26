import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Only these literal sources are executable. The unmodified JavaScript
// is checked before adding a test-only export of the assertion.
const range = "x <= value && value <= x + 2n";
const same = "value === x";
function fixture(cleanup, name) {
  return [`    try {
        yield await x;
        yield x + 1n;
        return await (x - 2n);
    } finally {
        yield await (${cleanup});
    }`, range, name];
}
const programs = [
  fixture("2n + x", "asyncYields"),
  fixture("x * x", "asyncYieldsBroken"),
  ["try { yield await x; throw await (x - 1n); } finally { yield await (x + 1n); }", range],
  ["const sent = yield await x; return await sent;", same],
  ["return yield await x;", same],
  ["try { yield x; return await x; } finally { throw await (x + 1n); }", same],
  ["try { try { yield x; return await x; } finally { yield x + 1n; } } finally { yield x + 2n; }", range],
  ["if (x) { yield await x; } return x;", same],
  ["yield await x; yield x; return await x;", same],
  ["throw await (x - 1n);", same],
  ["try { yield x; } finally { yield x + 1n; } yield x + 2n; return await x;", range],
  ["try { throw await x; } finally { yield x; return await x; }", same],
];

function compile(dir) {
  const files = programs.map(([body, post, fixture], i) => {
    const text = "export async function* values(x: bigint): AsyncGenerator<bigint, bigint, bigint> {\n" +
      body + "\n}\nfunction values_yields(x: bigint, value: bigint): boolean {\n    return " + post + ";\n}\n";
    if (fixture && readFileSync(new URL("../async/" + fixture + ".ts", import.meta.url), "utf8") !== text) {
      throw Error("Unexpected async generator fixture " + fixture);
    }
    const path = join(dir, "yield-" + i);
    writeFileSync(path + ".ts", text);
    return path;
  });
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...files.map(path => path + ".ts")]);
  return files;
}

const symbol = Symbol("sent");
const args = [99n, symbol, undefined, -9n, null];
const inputs = [-2n, 0n, 2n ** 128n + 1n];
function value(v) {
  if (typeof v === "bigint") return String(v);
  if (v === undefined) return "_";
  if (v === symbol) return "symbol";
  if (v === null) return "null";
  throw Error("Unexpected value or changed identity");
}

function describe(result, seen, test, x) {
  if (seen.has(result) || Reflect.ownKeys(result).join() !== "value,done") {
    throw Error("Invalid iterator result or reused wrapper");
  }
  seen.add(result);
  for (const key of ["value", "done"]) {
    const field = Object.getOwnPropertyDescriptor(result, key);
    if (!field.writable || !field.enumerable || !field.configurable) throw Error("Wrong result descriptor");
  }
  if (typeof result.done !== "boolean") throw Error("Missing done");
  if (result.done) return "=" + value(result.value);
  if (typeof result.value !== "bigint") throw Error("Expected bigint yield");
  return "+" + value(result.value) + ":" + test(x, result.value);
}

async function canonical(values, test, x) {
  const generator = values(x), outputs = [], seen = new Set();
  let reached = false, holds = true;
  while (true) {
    if (outputs.length > 15) throw Error("Unexpectedly long fixed generator");
    let result;
    try {
      result = await generator.next();
    } catch (e) {
      outputs.push("!" + value(e));
      break;
    }
    outputs.push(describe(result, seen, test, x));
    if (result.done) break;
    reached = true;
    holds &&= test(x, result.value);
  }
  return "canonical " + (reached && holds) + " " + outputs.join(",");
}

// In queue mode submit all requests synchronously. In stagger mode
// enqueue the next request at each microtask marker, even if its
// predecessor has not yet produced an iterator result.
function observe(values, test, x, label, stagger) {
  const generator = values(x), promises = new Set(), replies = [], seen = new Set();
  let tick = 0, submitted = 0;
  return new Promise((resolve, reject) => {
    function record(i, text) {
      replies.push(i + "@" + tick + text);
      if (replies.length === label.length) resolve(replies.join(","));
    }
    function send() {
      const i = submitted++;
      const method = label[i] === "N" ? "next" : label[i] === "R" ? "return" : "throw";
      const promise = generator[method](args[i]);
      if (promises.has(promise)) throw Error("Reused promise");
      promises.add(promise);
      promise.then(
        result => record(i, describe(result, seen, test, x)),
        reason => record(i, "!" + value(reason)),
      ).catch(reject);
    }
    function marker() {
      if (replies.length === label.length) return;
      if (++tick > 32) return reject(Error("Unresolved request in fixed schedule " + label));
      if (stagger && submitted < label.length) send();
      queueMicrotask(marker);
    }
    do send(); while (!stagger && submitted < label.length);
    queueMicrotask(marker);
  });
}

function sequences(n) {
  if (!n) return [""];
  return sequences(n - 1).flatMap(pre => ["N", "R", "T"].map(kind => pre + kind));
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-async-yields-"));
try {
  const files = compile(dir);
  const modeled = runLean("AsyncGeneratorYieldCases.lean", files);
  const actual = [];
  const histories = sequences(5);
  for (const [i, stem] of files.entries()) {
    const js = readFileSync(stem + ".js", "utf8");
    writeFileSync(stem + ".mjs", js + "\nexport { values_yields };\n");
    const { values, values_yields } = await import(pathToFileURL(stem + ".mjs"));
    for (const x of inputs) {
      const base = i + " " + x + " ";
      actual.push(base + await canonical(values, values_yields, x));
      for (const stagger of [false, true]) {
        for (const label of histories) {
          actual.push(base + (stagger ? "stagger " : "queue ") + label + " " +
            await observe(values, values_yields, x, label, stagger));
        }
      }
    }
  }
  compare(actual, modeled, "compiled async generator histories, yield assertions and FIFO markers");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
