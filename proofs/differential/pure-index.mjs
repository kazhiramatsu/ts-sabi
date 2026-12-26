import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// All programs are fixed. The untyped calls also distinguish bigint
// indices and the string "-0" from the numeric key -0.
const fixture = `
export function direct(x: string, i: number): string { return x[i]; }
export function weak(x: string, i: number): string {
    return i >= 0 && i < x.length ? x[i] : "";
}
export function guarded(x: string | number | null): boolean {
    return typeof x === "string" && x.length > 0 && x[0] === "A";
}
export function twice(x: string): boolean { return x[0] === x[0]; }
export function optional(x: string | null): string | undefined { return x?.[0]; }
`;

const texts = ["", "A", "AB", "\0", "e\u0301", "𝄞", "\ud800", "\udc00", "👩‍💻"];
const numbers = [0, -0, 1, -1, 0.5, NaN, Infinity, 4294967295];
const extra = [0n, 1n, -1n, "-0"];

function render(result) {
  if (result === undefined) return "undefined";
  if (typeof result === "boolean") return String(result);
  if (result === "") return "empty";
  if (typeof result === "string" && result.length === 1) return "unit" + result.charCodeAt(0);
  throw Error("Unexpected result");
}

function observe({ direct, weak, guarded, twice, optional }) {
  const rows = [];
  let calls, receiver, expectedKey, correct, throwing;
  function invoke(fn, x, throws, i = 0) {
    calls = 0;
    receiver = x;
    expectedKey = String(i);
    correct = true;
    throwing = throws;
    let result;
    try {
      result = render(fn(x, i));
    } catch (error) {
      if (!throws || !(error instanceof TypeError) || !calls) throw error;
      result = "TypeError";
    }
    rows.push([result, calls, correct, !calls].join(" "));
  }
  const saved = new Map();
  try {
    for (const name of new Set([...numbers, ...extra].map(String))) {
      saved.set(name, Object.getOwnPropertyDescriptor(String.prototype, name));
      Object.defineProperty(String.prototype, name, {
        configurable: true,
        get() {
          calls++;
          correct &&= Object.is(this, receiver) && name === expectedKey;
          if (throwing) throw new TypeError("index");
          return calls === 1 ? "!" : "?";
        },
      });
    }
    for (const text of texts) {
      for (const i of [0, 1, 2]) {
        const d = Object.getOwnPropertyDescriptor(Object(text), i);
        rows.push(d ? ["own", d.value.charCodeAt(0), d.writable, d.enumerable, d.configurable].join(" ") : "absent");
      }
      for (const throws of [false, true]) {
        for (const i of numbers) {
          invoke(direct, text, throws, i);
          invoke(weak, text, throws, i);
        }
        for (const key of extra) invoke(direct, text, throws, key);
        for (const fn of [guarded, twice, optional]) invoke(fn, text, throws);
      }
    }
    invoke(guarded, null, false);
    invoke(guarded, 7, false);
    invoke(optional, null, false);
  } finally {
    for (const [name, original] of saved) {
      if (original) Object.defineProperty(String.prototype, name, original);
      else delete String.prototype[name];
    }
  }
  return rows;
}

const temp = mkdtempSync(join(tmpdir(), "ts-pure-index-"));
try {
  const source = join(temp, "pure.ts");
  const entry = join(temp, "pure.mjs");
  mkdirSync(join(temp, "empty"));
  writeFileSync(source, fixture);
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", join(temp, "empty"), "--outDir", temp, source]);
  renameSync(join(temp, "pure.js"), entry);
  const js = readFileSync(entry, "utf8");
  const actual = observe(await import(pathToFileURL(entry)));
  compare(actual, runLean("PureIndexCases.lean", [], js), "string index reads, descriptors and getter observations");
} finally {
  rmSync(temp, { recursive: true, force: true });
}
