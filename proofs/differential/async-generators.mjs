import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

// Exercise every four-call schedule against the same fixed generator
// bodies as AsyncGeneratorCases.lean. Record callbacks in settlement
// order, carrying each request's original index through the observation.
if (process.argv.length !== 2) throw Error("This check takes no arguments.");

async function* echo() { return yield 10n; }
async function* recover() {
  try { yield 1n; }
  catch (error) {
    if (error !== 9n) throw error;
    yield 2n;
  }
}
async function* protect() { try { yield 1n; } finally { yield 2n; } }
async function* replace() { try { yield 1n; } finally { throw 9n; } }
async function* fail() { throw 9n; }
async function* explicit() { return 11n; }
async function* empty() {}
async function* yieldValue(value) { yield value; }
async function* catchValue(value) { try { return value; } catch { yield 2n; } }

const ref4 = Object.freeze({}), ref5 = Promise.resolve(123n), ref6 = Object.freeze({});
const symbol = Symbol("sent");
function encode(value) {
  if (value === ref4) return "ref4";
  if (value === ref5) return "ref5";
  if (value === ref6) return "ref6";
  if (value === symbol) return "symbol";
  if (typeof value === "bigint" || typeof value === "boolean" ||
      value === undefined || value === null) return String(value);
  throw Error("Unexpected value or identity.");
}

const rows = [];
async function test(label, generator, sequence, serial = false, ret = 6n, args) {
  const calls = new Set(), results = new Set(), replies = [], handlers = [];
  for (const [index, kind] of [...sequence].entries()) {
    const arg = args ? args[index] : kind === "N" ? 8n : kind === "R" ? ret : 9n;
    const promise = kind === "N" ? generator.next(arg) :
      kind === "R" ? generator.return(arg) : generator.throw(arg);
    if (calls.has(promise)) throw Error("Promise reused " + label);
    calls.add(promise);
    const done = promise.then(
      result => {
        if (results.has(result) || !Object.hasOwn(result, "value") ||
            !Object.hasOwn(result, "done") || typeof result.done !== "boolean") {
          throw Error("Invalid iterator result " + label);
        }
        results.add(result);
        replies.push(index + (result.done ? "=" : "+") + encode(result.value));
      },
      reason => replies.push(index + "!" + encode(reason)),
    );
    handlers.push(done);
    if (serial) await done;
  }
  await Promise.all(handlers);
  rows.push(label + " " + replies.join(","));
}

let schedules = [""];
for (let i = 0; i < 4; i++) {
  schedules = schedules.flatMap(prefix => ["N", "R", "T"].map(kind => prefix + kind));
}
for (const body of [echo, recover, protect, replace, fail, explicit, empty]) {
  for (const seq of schedules) {
    for (const serial of [false, true]) {
      await test(body.name + "/" + seq + (serial ? "/serial" : "/queued"), body(), seq, serial);
    }
  }
}

for (const label of ["resolve", "reject", "throw"]) {
  const value = {
    then(resolve, reject) {
      if (this !== value) throw Error("Unexpected receiver");
      if (label === "throw") throw 9n;
      if (label === "resolve") { resolve(12n); reject(9n); }
      else { reject(9n); resolve(12n); }
    },
  };
  await test(label + "/initial", echo(), "RNT", false, value);
  await test(label + "/yield", yieldValue(value), "NN");
  await test(label + "/completed", empty(), "NRN", false, value);
  await test(label + "/inject", recover(), "NRN", false, value);
}
for (const serial of [false, true]) {
  await test("native/" + (serial ? "serial" : "queued"), recover(), "NRN", serial, Promise.reject(9n));
}
await test("native/reject", yieldValue(Promise.reject(9n)), "NN");
await test("native/catch", catchValue(Promise.reject(9n)), "NN");
await test("native/fulfill", yieldValue(Promise.resolve(5n)), "NN");

const obj = {}, marker = {};
function changeAndThrow() { Object.setPrototypeOf(obj, marker); throw 9n; }
function inspect() { return Object.getPrototypeOf(obj) === marker ? "changed" : "clean"; }
const getter = { get then() { return changeAndThrow(); } };
const pending = test("getter/reject", yieldValue(getter), "NN");
rows.push("getter/before " + inspect());
await pending;
rows.push("getter/after " + inspect());
async function* action() { changeAndThrow(); }
await test("action/reject", action(), "NN");

// Compile and execute this fixed fixture only. Lean independently
// reads both the file on disk and the fresh JavaScript emission.
const fixture = String.raw`export async function* stream(x: bigint): AsyncGenerator<bigint, bigint, bigint> {
    try {
        const sent = yield await (x * 2n);
        if (sent) {
            yield await sent;
        }
        return await (x + 1n);
    } finally {
        yield -x;
    }
}
`;
if (readFileSync(new URL("../async/async-generator.ts", import.meta.url), "utf8") !== fixture) {
  throw Error("Unexpected async generator fixture.");
}
const dir = mkdtempSync(join(tmpdir(), "ts-verify-async-generators-"));
try {
  const src = join(dir, "async-generator.ts");
  const entry = join(dir, "async-generator.mjs");
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  writeFileSync(src, fixture);
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, src]);
  renameSync(join(dir, "async-generator.js"), entry);
  const modeled = runLean("AsyncGeneratorCases.lean", [src, entry]);
  const { stream } = await import(pathToFileURL(entry));
  const fiveCalls = schedules.flatMap(prefix => ["N", "R", "T"].map(kind => prefix + kind));
  for (const x of [-7n, 0n, 2n ** 100n + 3n]) {
    for (const sent of [0n, -3n, undefined, false, ref4, null, symbol, ref5]) {
      const args = [91n, sent, ref6, -73n, undefined];
      for (const seq of fiveCalls) {
        const label = [x, encode(sent), seq].join(" ");
        await test(label, stream(x), seq, false, undefined, args);
      }
    }
  }
  compare(rows, modeled, "async-generator histories");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
