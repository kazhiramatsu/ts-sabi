import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Compile and execute only this closed set of literal expressions.
const programs = [
  ["all", "x, x < 0n ? Promise.reject(-x) : Promise.resolve(x + 1n), 3n * x", "all"],
  ["allSettled", "Promise.resolve(x * x), Promise.reject(-x), x + 1n", "allSettled"],
  ["any", "Promise.reject(x), x < 0n ? Promise.reject(x - 1n) : x + 1n", "any"],
  ["race", "x < 0n ? Promise.reject(x) : Promise.resolve(x + 1n), -x", "race"],
  ["race", "", "raceEmpty"],
  ["all", ""], ["allSettled", ""], ["any", ""],
  ["all", "Promise.resolve(x), Promise.reject(-x), Promise.reject(x + 1n), x"],
  ["all", "x, Promise.resolve<bigint>(-x), x, x * x, -1n"],
  ["allSettled", "x, x, Promise.reject(x), Promise.reject(x)"],
  ["any", "Promise.reject(x), Promise.reject<bigint>(x + 1n), Promise.reject(-x)"],
  ["any", "Promise.reject(x), Promise.resolve(-x), x + 1n, Promise.reject(x)"],
  ["race", "x, Promise.reject(x + 1n), Promise.resolve(x * x)"],
  ["race", "Promise.reject(x), Promise.reject(-x), Promise.resolve(x - 1n)"],
  ["race", "x <= 0n && x !== -1n ? (x - -1n) : -x"],
  ["allSettled", "x, x, x, x, x, x, x, x, x, x, x, x"],
];
const args = [-(2n ** 128n + 1n), -5n, -1n, 0n, 1n, 17n, 2n ** 128n + 1n];

function compile(dir) {
  const paths = programs.map(([method, items, fixture], i) => {
    const result = method === "all" ? "bigint[]" :
      method === "allSettled" ? "PromiseSettledResult<bigint>[]" : "bigint";
    const ts = "export function use(x: bigint): Promise<" + result + "> {\n" +
      "    return Promise." + method + "([" + items + "]);\n}\n";
    if (fixture && readFileSync(new URL("../async/" + fixture + ".ts", import.meta.url), "utf8") !== ts) {
      throw Error("Unexpected combinator fixture " + fixture);
    }
    const path = join(dir, "program-" + i);
    writeFileSync(path + ".ts", ts);
    return path;
  });
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...paths.map(path => path + ".ts")]);
  for (const stem of paths) renameSync(stem + ".js", stem + ".mjs");
  return paths;
}

function big(value) {
  if (typeof value !== "bigint") throw Error("Expected a bigint");
  return String(value);
}

function field(object, key, enumerable = true, configurable = true) {
  const prop = Object.getOwnPropertyDescriptor(object, key);
  if (!prop?.writable || prop.enumerable !== enumerable || prop.configurable !== configurable) {
    throw Error("Unexpected descriptor " + key);
  }
  return prop.value;
}

function array(values) {
  if (!Array.isArray(values)) throw Error("Expected array");
  const length = field(values, "length", false, false);
  const keys = Reflect.ownKeys(values);
  if (keys.length !== length + 1 || keys[length] !== "length") throw Error("Wrong array shape");
  const seen = new Set();
  return "[" + Array.from({ length }, (_, i) => {
    if (keys[i] !== String(i)) throw Error("Missing index");
    const v = field(values, i);
    if (typeof v === "bigint") return big(v);
    if (seen.has(v)) throw Error("Shared allSettled record");
    seen.add(v);
    const status = field(v, "status");
    if (!["fulfilled", "rejected"].includes(status)) throw Error("Wrong status");
    const key = status === "fulfilled" ? "value" : "reason";
    if (Reflect.ownKeys(v).join() !== "status," + key) throw Error("Unexpected snapshot fields");
    return (status === "fulfilled" ? "+" : "-") + big(field(v, key));
  }).join(",") + "]";
}

// At the first microtask checkpoint, only observers attached to results
// already settled at registration have run. The next checkpoint includes
// observers enqueued by input reactions. Pending forever is a Lean theorem.
async function observe(use, x) {
  let result = "pending";
  const promise = use(x);
  if (Object.getPrototypeOf(promise) !== Promise.prototype) throw Error("Expected native promise");
  const observer = promise.then(
    value => { result = Array.isArray(value) ? "ok" + array(value) : "ok:" + big(value); },
    reason => { result = reason instanceof AggregateError ?
      "errors" + array(field(reason, "errors", false)) : "reject:" + big(reason); },
  );
  await Promise.resolve();
  const initial = result;
  await Promise.resolve();
  if (result !== "pending") await observer;
  return initial + " " + result;
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-combinators-"));
try {
  const files = compile(dir);
  const modeled = runLean("CombinatorSourceCases.lean", files);
  const actual = [];
  for (const [id, stem] of files.entries()) {
    const { use } = await import(pathToFileURL(stem + ".mjs"));
    for (const x of args) actual.push(id + " " + x + " " + await observe(use, x));
  }
  compare(actual, modeled, "compiled combinator runs at two microtask checkpoints");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
