import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { promiseHooks } from "node:v8";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Compile only the fixed text below. Checked-in files are read as
// drift checks and never loaded as executable input.

function example(code, post, rejects = false) {
  return [`export function use(x: bigint): Promise<bigint> {
    return ${code};
}
function use_${rejects ? "rejects" : "ensures"}(x: bigint, result: bigint): boolean {
    return result === ${post};
}`];
}

const programs = [
  [`export function use(x: bigint): Promise<bigint> {
  return Promise.resolve(x)
    .then(y => Promise.resolve(y + 1n).then(z => z * y + x))
    .then(v => Promise.reject(v + 2n))
    .catch((e: bigint) => Promise.resolve(e - 1n))
    .then(n => n + 3n);
}
function use_ensures(x: bigint, result: bigint): boolean {
  return result === x * x + 2n * x + 4n;
}`, "adoption"],
  [`export function use(x: bigint): Promise<bigint> {
  return Promise.reject<bigint>(x)
    .then(y => Promise.resolve(y + 50n))
    .catch((e: bigint) => {
      return Promise.reject<bigint>(e + 1n).catch((z: bigint) => {
        throw x + e + z;
      });
    });
}
function use_rejects(x: bigint, reason: bigint): boolean {
  return reason === 3n * x + 1n;
}`, "adoptionReject"],
  [`export function use(x: bigint): Promise<bigint> {
  return Promise.resolve(x + 1n)
    .then(y => Promise.resolve(y + x).then(z => {
      const delta = y - z;
      throw delta * x;
    }))
    .then(undefined, (e: bigint) => Promise.resolve(e + 1n));
}
function use_ensures(x: bigint, result: bigint): boolean {
  return result === 1n - x * x;
}`, "adoptionThrow"],
  [`export function use(x: bigint): Promise<bigint> {
  return Promise.resolve(x)
    .then(y => Promise.resolve(y + 1n).then(z => z + y))
    .then(v => v - 1n);
}
function use_ensures(x: bigint, result: bigint): boolean {
  return result === x;
}`, "adoptionBroken"],
  [`export function use(x: bigint): Promise<bigint> {
  return Promise.resolve(x).then(y => Promise.resolve(y).then(z => {
    if (z < 0n) {
      throw z;
    }
    return z;
  }));
}
function use_ensures(x: bigint, result: bigint): boolean {
  return result === x;
}`, "adoptionStatusBroken"],
  example("Promise.resolve(x).then(y => Promise.resolve(y))", "x"),
  example("Promise.resolve(x).then(y => Promise.reject(y + x))", "2n * x", true),
  example("Promise.reject<bigint>(x).catch((e: bigint) => Promise.reject(e))", "x", true),
  example("Promise.resolve(x).catch((e: bigint) => Promise.reject(e))", "x"),
  example("Promise.reject<bigint>(x).then(y => Promise.resolve(y))", "x", true),
  example("Promise.reject<bigint>(x).then().then(y => y + 1n, (e: bigint) => Promise.resolve(e - 1n))", "x - 1n"),
  example("Promise.resolve(x).then(y => Promise.resolve(y + x), (e: bigint) => Promise.reject(e))", "x + x"),
  example("Promise.resolve(x).then(y => { throw y; }).catch((e: bigint) => Promise.reject(e).catch((n: bigint) => n * e + x))", "x * x + x"),
  example("Promise.resolve(x).then(y => Promise.resolve(y).then(z => z + x)).then(v => Promise.resolve(v + 1n).then(z => v + z))", "4n * x + 1n"),
  example("Promise.resolve(x).then(y => { if (y < 0n) { throw y; } return y; }).catch((e: bigint) => Promise.resolve(-e))", "x"),
  example("Promise.resolve(x).then(y => Promise.resolve(y).then(z => { if (z < 0n) { throw z; } return z; })).catch((e: bigint) => Promise.resolve(-e))", "x"),
];

function compile(dir) {
  const files = programs.map(([text, fixture], i) => {
    const source = text + "\n";
    if (fixture && readFileSync(new URL("../async/" + fixture + ".ts", import.meta.url), "utf8") !== source) {
      throw Error("Unexpected adoption fixture " + fixture);
    }
    const stem = join(dir, "adoption-" + i);
    writeFileSync(stem + ".ts", source);
    return stem;
  });
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...files.map(path => path + ".ts")]);
  return files;
}

// Trace captured arguments on a second copy. An expression arrow is a
// bigint expression or a native promise. __note always returns true.
function instrument(js) {
  return `export const __trace = [];
function __note(x) { __trace.push(x); return true; }
` + js.replace(/(?:\(([a-z])\)|\b([a-z])) => (\{?)/g, (arrow, grouped, plain, block) =>
    arrow + "__note(" + (grouped || plain) + ")" + (block ? "; " : " && "));
}

// Track the actual promise whose reaction runs. A returned promise
// causes a second dispatch for the same target (thenable job), then a
// reaction for the implicit .then result. Omit only our await observer,
// identified by its parent and its synchronous registration window.
async function observe(use, check, reject, x) {
  const ids = new Map();
  const jobs = [];
  let observer;
  let target;
  let registering = false;
  let insideProgram = true;
  const stop = promiseHooks.createHook({
    init(p, parent) {
      if (registering && parent === target) {
        observer = p;
        registering = false;
      } else if (insideProgram) {
        ids.set(p, ids.size);
      }
    },
    before(p) {
      if (p !== observer) {
        jobs.push(ids.get(p));
        insideProgram = true;
      }
    },
    after() {
      insideProgram = false;
    }
  });

  let value;
  let failed = false;
  try {
    target = use(x);
    // The caller awaiting observe() allocates another promise outside
    // this window. Every dispatched job must still have a known id.
    insideProgram = false;
    registering = true;
    value = await target;
  } catch (reason) {
    value = reason;
    failed = true;
  } finally {
    stop();
  }
  if (!observer || jobs.includes(undefined)) throw Error("Unidentified promise job");
  if (typeof value !== "bigint") throw Error("Expected a bigint completion, got " + value);
  const result = (failed ? "throw(" : "ok(") + value + ")";
  return [result, failed === reject && check(x, value), jobs.length, jobs.join("/")];
}

const large = 2n ** 128n + 1n;
const inputs = [-large, -5n, -2n, 0n, 1n, 3n, 5n, large];
const dir = mkdtempSync(join(tmpdir(), "ts-verify-adoptions-"));
try {
  const files = compile(dir);
  const modeled = runLean("PromiseAdoptionCases.lean", files);
  const actual = [];
  for (const [i, stem] of files.entries()) {
    const js = readFileSync(stem + ".js", "utf8");
    const rejecting = js.includes("function use_rejects(");
    const name = rejecting ? "use_rejects" : "use_ensures";
    writeFileSync(stem + ".mjs", js + "\nexport { " + name + " as check };\n");
    writeFileSync(stem + "-trace.mjs", instrument(js));
    const { use, check } = await import(pathToFileURL(stem + ".mjs"));
    const { use: traced, __trace } = await import(pathToFileURL(stem + "-trace.mjs"));
    for (const x of inputs) {
      __trace.length = 0;
      const original = await observe(use, check, rejecting, x);
      const measured = await observe(traced, check, rejecting, x);
      if (original.join("/") !== measured.join("/")) throw Error("Instrumented result differs");
      actual.push([i, x, ...original, "[" + __trace.join("/") + "]"].join(" "));
    }
  }
  compare(actual, modeled, "nested promise returns, callback arguments, throws, dispatch order and contracts");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
