import { mkdirSync, mkdtempSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

// Only this fixed TypeScript fixture is compiled and imported. The test
// compares the returned promise, effects and heap at each checkpoint.
if (process.argv.length !== 2) throw Error("This check takes no arguments.");

const fixture = String.raw`
type Mark = (event: bigint) => void;
async function failingChild(): Promise<never> { throw 8n; }
async function returningChild() { return 4n; }

export async function done() {}
export async function synchronous(mark: Mark) {
  mark(1n);
  return 2n;
}
export async function interrupted(mark: Mark) {
  mark(1n);
  const value = await 7n;
  mark(2n);
  return value;
}
export async function twice(mark: Mark) {
  mark(1n);
  const x = await 7n;
  mark(2n);
  const y = await x;
  mark(3n);
  return y;
}
export async function thrown(mark: Mark) {
  mark(1n);
  throw 8n;
}
export async function effectThrew(mark: Mark) {
  function fail() { mark(4n); throw 8n; }
  fail();
  mark(5n);
}
export async function rejected() { return await failingChild(); }
export async function caught(mark: Mark) {
  try { return await failingChild(); }
  catch (error) { mark(5n); return error; }
}
export async function cleanup(mark: Mark) {
  try { return 5n; }
  finally { mark(1n); await undefined; mark(2n); }
}
export async function overrideReturn() {
  try { return 5n; }
  finally { await undefined; throw 8n; }
}
export async function overrideThrow() {
  try { throw 8n; }
  finally { await undefined; return 5n; }
}
export async function parent(mark: Mark) {
  async function child() {
    mark(2n);
    await undefined;
    mark(4n);
    return 6n;
  }
  mark(1n);
  const p = child();
  mark(3n);
  const x = await p;
  mark(5n);
  return x;
}
export async function returnChild() { return returningChild(); }
export async function awaitChild() { return await returningChild(); }
export async function thenable(mark: Mark) {
  const obj: object = {
    get then() {
      mark(this === obj ? 2n : 90n);
      return function (this: unknown, resolve: Mark, reject: Mark) {
        mark(this === obj ? 3n : 91n);
        resolve(7n);
        reject(8n);
      };
    }
  };
  mark(1n);
  const value = await obj;
  mark(4n);
  return value;
}
export async function getterFails(mark: Mark) {
  const obj: object = { get then() { mark(2n); throw 8n; } };
  try { mark(1n); return await obj; }
  catch (error) { mark(5n); return error; }
}
`;

const checkpoints = [
  ["done", 0], ["synchronous", 0], ["interrupted", 1], ["twice", 2],
  ["thrown", 0], ["effectThrew", 0], ["rejected", 1], ["caught", 1],
  ["cleanup", 1], ["overrideReturn", 1], ["overrideThrow", 1], ["parent", 2],
  ["returnChild", 2], ["awaitChild", 1], ["thenable", 2], ["getterFails", 1],
];
const pending = Symbol("pending");
function value(v) {
  if (v === pending) return "pending";
  if (v === undefined) return "undefined";
  if (typeof v === "bigint") return v + "n";
  throw Error("Unexpected async result");
}

async function runNode(temp) {
  const source = join(temp, "async.ts");
  const entry = join(temp, "async.mjs");
  const typeRoots = join(temp, "empty");
  mkdirSync(typeRoots);
  writeFileSync(source, fixture);
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", temp, source]);
  renameSync(join(temp, "async.js"), entry);
  const functions = await import(pathToFileURL(entry));
  const rows = [];
  for (const [name, lastCheckpoint] of checkpoints) {
    for (let count = 0; count <= lastCheckpoint; count++) {
      const events = [];
      const state = { last: "-" };
      const promise = functions[name](event => {
        state.last = event;
        events.push(event);
      });
      // These scenarios have a single live job at each suspension. A
      // sentinel races the observed promise after the specified turns.
      for (let i = 0; i < count; i++) await 0;
      const trace = "[" + events.join() + "] " + state.last;
      const status = await Promise.race([promise, pending]).then(value, e => "reject:" + value(e));
      rows.push(name + " " + count + " " + status + " " + trace);
    }
  }
  return rows;
}

const temp = mkdtempSync(join(tmpdir(), "ts-verify-async-"));
try {
  compare(await runNode(temp), runLean("AsyncFunctionCases.lean"),
    "async function checkpoints from the fixed tsc-rs fixture");
} finally {
  rmSync(temp, { recursive: true, force: true });
}
