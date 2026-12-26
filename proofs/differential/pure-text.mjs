import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Fixed sources only. Some calls deliberately cross the declared input
// boundary so the extra safety check has a chance to reject them.
const fixture = `
export function size(x: string): number { return x.length; }
export function nonempty(x: string | null): boolean { return x !== null && x.length > 0; }
export function guarded(x: string | number): number {
    if (x === 0) return 0;
    return (x as string).length;
}
export function twice(x: string | number): number {
    return (x as string).length + (x as string).length;
}
`;

const texts = ["", "A", "\0", "e\u0301", "日本語", "𝄞", "\ud800", "\udc00", "👩‍💻"];
const numbers = [0, -0, 1, -1, NaN, Infinity];

function observe({ size, nonempty, guarded, twice }) {
  const procedures = [size, nonempty, guarded, twice];
  const rows = [];
  let calls, expected, correct, throws;
  function getLength() {
    calls++;
    correct &&= Object.is(this, expected);
    if (throws) throw new TypeError("length");
    return 40 + calls;
  }
  function invoke(fn, input, throwing = false) {
    calls = 0;
    expected = input;
    correct = true;
    throws = throwing;
    let result;
    try {
      result = fn(input);
    } catch (error) {
      if (!throwing || !(error instanceof TypeError) || !calls) throw error;
      result = "TypeError";
    }
    rows.push([result, calls, correct, !calls].join(" "));
  }

  // Exercise a getter on the prototype in this temporary test process.
  const original = Object.getOwnPropertyDescriptor(Number.prototype, "length");
  try {
    Object.defineProperty(Number.prototype, "length", { get: getLength, configurable: true });
    for (const text of texts) {
      const d = Object.getOwnPropertyDescriptor(Object(text), "length");
      rows.push(["own", d.value, d.writable, d.enumerable, d.configurable].join(" "));
      for (const fn of procedures) invoke(fn, text);
    }
    invoke(nonempty, null);
    for (const n of numbers) {
      for (const throwing of [false, true]) {
        for (const fn of procedures) invoke(fn, n, throwing);
      }
    }
    for (const inherited of [false, true]) {
      const owner = Object.defineProperty({}, "length", { get: getLength, configurable: true });
      calls = 0;
      correct = true;
      expected = inherited ? Object.create(owner) : owner;
      throws = false;
      const value = size(expected);
      rows.push(["lookalike", inherited, value, calls, correct].join(" "));
    }
  } finally {
    if (original) Object.defineProperty(Number.prototype, "length", original);
    else delete Number.prototype.length;
  }
  return rows;
}

const temp = mkdtempSync(join(tmpdir(), "ts-pure-text-"));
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
  compare(actual, runLean("PureTextCases.lean", [], js), "string length reads, descriptors and getter observations");
} finally {
  rmSync(temp, { recursive: true, force: true });
}
