import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Execute only pinned, closed module sources, after strict type checking.
// Compare the actual return and private postcondition, including cases
// where a separate typed bounds check rejects a JavaScript undefined.
const fixtures = [
  ["arrayRead", String.raw`export function lookup(xs: readonly bigint[], i: number): bigint | undefined {
    if (Number.isInteger(i) && i >= 0 && i < xs.length) return xs[i];
    return undefined;
}

function lookup_ensures(xs: readonly bigint[], i: number, result: bigint | undefined): boolean {
    return Number.isInteger(i) && i >= 0 && i < xs.length
        ? result === xs.at(i)
        : result === undefined;
}
`],
  ["arrayLast", String.raw`export function last(xs: readonly bigint[]): bigint | undefined {
    return xs.at(-1);
}

function last_ensures(xs: readonly bigint[], result: bigint | undefined): boolean {
    return xs.length === 0 ? result === undefined : result === xs[xs.length - 1];
}
`],
  ["arrayLength", String.raw`export function count(xs: readonly bigint[]): number {
    return xs.length;
}

function count_ensures(values: readonly bigint[], result: number): boolean {
    return result === values.length;
}
`],
  ["arrayReadFault", String.raw`export function relative(xs: readonly bigint[], i: number): bigint | undefined {
    return xs.at(i);
}

function relative_ensures(xs: readonly bigint[], i: number, result: bigint | undefined): boolean {
    return result === (Number.isInteger(i) && i >= 0 && i < xs.length ? xs[i] : undefined);
}
`],
  ["arrayBoundsFault", String.raw`export function head(xs: readonly bigint[]): bigint | undefined {
    return xs[0];
}

function head_ensures(xs: readonly bigint[], result: bigint | undefined): boolean {
    return result === xs.at(0);
}
`],
  ["arraySpecFault", String.raw`export function first(xs: readonly bigint[]): bigint | undefined {
    return xs.at(0);
}

function first_ensures(xs: readonly bigint[], result: bigint | undefined): boolean {
    return result === xs[0];
}
`],
];

const sources = [
  "xs[i]", "xs.at(i)", "xs.at(0)", "xs[0]", "xs.at(-1)", "xs[xs.length - 1]",
  "xs.length > 0 ? xs.at(i) : undefined",
  "xs.length !== 0 ? xs[0] : undefined",
  "Number.isInteger(i) && i >= 0 && i < xs.length ? xs[i] : xs.at(-1)",
  "Number.isInteger(i) && 0 <= i && xs.length > i ? xs.at(i) : undefined",
  "Number.isInteger(i) && i >= 0 && i < xs.length ? xs.at(0) : xs.at(i)",
  "xs.length === 0 ? undefined : Number.isInteger(i) && i >= 0 && i < xs.length ? xs[i] : xs[xs.length-1]",
];

const keys = [
  NaN, -0, 0, Infinity, -Infinity, Number.MIN_VALUE, -Number.MIN_VALUE,
  Number.MAX_VALUE, -Number.MAX_VALUE, 2 ** 32 - 2, 2 ** 32 - 1, 2 ** 32,
  2 ** 53 - 1, 2 ** 53, -(2 ** 53), 0.9999999999999999, -0.9999999999999999,
  1.0000000000000002, -1.0000000000000002,
  ...Array.from({ length: 73 }, (_, i) => (i - 36) / 2),
];
const huge = 2n ** 256n + 1n;
const samples = [
  [], [0n], [1n], [-1n], [0n, 1n], [1n, -1n], [0n, 1n, 2n], [2n, 0n, 1n], [1n, 1n, 1n],
  [huge, -huge], [0n, 2n ** 128n, 1n, -(2n ** 128n)],
  Array.from({ length: 17 }, (_, n) => BigInt(n - 8)),
];
const mixed = [undefined, null, 2n ** 128n, -0, NaN, true, "\uD800b", Infinity, false];

function rank(n) {
  if (Number.isNaN(n)) return "nan";
  if (Object.is(n, -0)) return "-z";
  const bits = Buffer.alloc(8);
  bits.writeDoubleBE(Math.abs(n));
  return (n < 0 ? "-" : "") + bits.readBigUInt64BE();
}
function encode(value) {
  if (value === undefined) return "u";
  if (value === null) return "null";
  if (typeof value === "bigint") return "i" + value;
  if (typeof value === "number") return "n" + rank(value);
  if (typeof value === "boolean") return "b" + value;
  if (typeof value === "string") return "s" + value.split("").map(c => c.charCodeAt(0)).join(",");
  throw Error("Unexpected return type");
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-array-read-"));
try {
  const empty = join(dir, "empty");
  mkdirSync(empty);
  const modules = [];
  for (const [name, text] of fixtures) {
    if (readFileSync(new URL("../arrays/" + name + ".ts", import.meta.url), "utf8") !== text) {
      throw Error("Unexpected array fixture " + name);
    }
    modules.push([name, text]);
  }
  for (const [n, body] of sources.entries()) {
    const expected = sources[(n * 5 + 1) % sources.length];
    modules.push(["case" + n,
      "export function f(xs: readonly bigint[], i: number): bigint | undefined { return " + body + "; }" +
      "function f_ensures(xs: readonly bigint[], i: number, result: bigint | undefined): boolean {" +
      "return result === (" + expected + "); }"
    ]);
  }
  const stems = modules.map(([name, text]) => {
    const stem = join(dir, name);
    writeFileSync(stem + ".ts", text);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--target", "esnext", "--module", "esnext",
    "--noEmitOnError", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", empty, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("ArrayReadCases.lean", stems, keys.map(rank).join("\n"));
  const actual = keys.map((key, k) =>
    ["mixed", k, encode(mixed.length), encode(mixed[key]), encode(mixed.at(key))].join(" "));
  for (const [n, stem] of stems.entries()) {
    const module = await import(pathToFileURL(stem + ".mjs"));
    const [name] = Object.keys(module);
    const implementation = module[name];
    const checked = stem + "-checked.mjs";
    // Export the private postcondition from a separate copy. Lean sees
    // exactly the original output produced by tsc-rs.
    writeFileSync(checked, readFileSync(stem + ".mjs", "utf8") + "\nexport { " + name + "_ensures };\n");
    const check = (await import(pathToFileURL(checked)))[name + "_ensures"];
    for (const [j, xs] of samples.entries()) {
      const positions = implementation.length === 2 ? keys : [0];
      for (const [k, i] of positions.entries()) {
        const args = implementation.length === 2 ? [xs, i] : [xs];
        const value = implementation(...args);
        const post = check(...args, value);
        actual.push([n, j, k, encode(value), post].join(" "));
      }
    }
  }
  compare(actual, modeled, "dense array read cases");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
