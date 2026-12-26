import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Only these exact, controlled sources and generated edits run in Node.
const fixtures = [
  ["sparseWrite", String.raw`export function patch(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out[4] = value;
    delete out[1];
    return out;
}

function patch_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === (xs.length < 5 ? 5 : xs.length) &&
        Object.hasOwn(result, i) === (i === 4 || (i !== 1 && Object.hasOwn(xs, i))) &&
        result[i] === (i === 4 ? value : i === 1 ? undefined : xs[i]);
}
`],
  ["sparseResize", String.raw`export function shrinkGrow(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out.length = 2;
    out.length = 6;
    out[4] = undefined;
    return out;
}

function shrinkGrow_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === 6 &&
        Object.hasOwn(result, i) === (i === 4 || (Object.hasOwn(xs, i) && i < 2)) &&
        result[i] === (Object.hasOwn(xs, i) && i < 2 ? xs[i] : undefined);
}
`],
  ["sparseDelete", String.raw`export function remove(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out[1] = value;
    delete out[1];
    return out;
}

function remove_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === (xs.length < 2 ? 2 : xs.length) &&
        Object.hasOwn(result, i) === (i !== 1 && Object.hasOwn(xs, i)) &&
        result[i] === (i === 1 ? undefined : xs[i]);
}
`],
  ["sparseBoundary", String.raw`export function boundary(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out[4294967295] = value;
    out.length = 0;
    return out;
}

function boundary_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === 0 &&
        Object.hasOwn(result, i) === (i === 4294967295) &&
        result[i] === (i === 4294967295 ? value : undefined);
}
`],
  ["sparseFault", String.raw`export function missing(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out.length = 0;
    out[3] = undefined;
    return out;
}

function missing_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === 4 &&
        Object.hasOwn(result, i) === false &&
        result[i] === undefined;
}
`],
  ["sparseLengthFault", String.raw`export function deleteLength(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out[1] = value;
    delete out[1];
    return out;
}

function deleteLength_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === xs.length &&
        Object.hasOwn(result, i) === (i !== 1 && Object.hasOwn(xs, i)) &&
        result[i] === (i === 1 ? undefined : xs[i]);
}
`],
];

const edits = [
  "out[0]=v;",
  "out[2]=undefined;delete out[2];",
  "out.length=6;out[4]=v;",
  "out.length=1;out.length=5;",
  "out[4294967294]=v;",
  "out[4294967295]=v;out[2]=undefined;out.length=1;",
  "out[1]=-7n;out[2]=9n;delete out[1];",
  "out[2]=v;out.length=1;out.length=3;",
];

const keys = [
  NaN, -0, 0, Infinity, -Infinity, Number.MIN_VALUE, -Number.MIN_VALUE,
  Number.MAX_VALUE, -Number.MAX_VALUE, 2 ** 32 - 2, 2 ** 32 - 1, 2 ** 32,
  2 ** 53 - 1, 2 ** 53, -(2 ** 53), 0.9999999999999999, -0.9999999999999999,
  1.0000000000000002, -1.0000000000000002,
  ...Array.from({ length: 21 }, (_, i) => i - 8),
];
const huge = 2n ** 256n + 1n;
const samples = [
  [], [0n], [1n], [-1n], [0n, 1n], [1n, -1n], [0n, 1n, 2n], [2n, 0n, 1n], [1n, 1n, 1n],
  [huge, -huge], [0n, 2n ** 128n, 1n, -(2n ** 128n)],
  Array.from({ length: 17 }, (_, n) => BigInt(n - 8)),
];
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

const operations = [
  (a, i) => { a[i] = undefined; },
  (a, i) => { a[i] = 17n; delete a[i]; },
  (a, i) => { a.length = i; },
  (a, i) => { Object.defineProperty(a, "2", { configurable: false }); a.length = i; },
  (a, i) => {
    Object.defineProperty(a, "1", { configurable: false });
    Object.defineProperty(a, "3", { configurable: false });
    Object.defineProperty(a, "length", { value: i, writable: false });
  },
  (a, i) => { Object.defineProperty(a, "length", { writable: false }); a[i] = -1n; },
  (a, i) => { Object.defineProperty(a, "length", { writable: false }); a.length = i; },
  (a, i) => {
    Object.defineProperty(a, "length", { writable: false });
    Object.defineProperty(a, "length", { value: i });
  },
  (a, i) => { Object.preventExtensions(a); a[i] = 18n; },
  (a, i) => { Object.preventExtensions(a); a.length = i; },
  (a, i) => { Object.defineProperty(a, "2", { configurable: false }); delete a[i]; },
  (a, i) => { a[i] = 7n; a.length = 1; a.length = 6; },
];

function observe(op, i) {
  const a = [1n, 2n, 3n, 4n, 5n];
  let error = "ok";
  try {
    op(a, i);
  } catch (e) {
    if (!(e instanceof TypeError || e instanceof RangeError)) throw e;
    error = e.name;
  }
  const writable = Object.getOwnPropertyDescriptor(a, "length").writable;
  const probes = [0, 1, 2, 3, 4, 7, 4294967294, 4294967295, i];
  const cells = probes.map(k => Object.hasOwn(a, k) ? encode(a[k]) : "-");
  return [error, a.length, writable, ...cells, encode(a.at(i)), encode(a.at(-1))].join(" ");
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-array-sparse-"));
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
  for (const [n, code] of edits.entries()) {
    modules.push(["case" + n,
      "export function f(xs: readonly bigint[],v: bigint,i: number): (bigint | undefined)[]{" +
      "const out: (bigint | undefined)[]=[...xs];" + code + "return out;}" +
      "function f_ensures(xs: readonly bigint[],v: bigint,i: number,r: (bigint | undefined)[]): boolean {" +
      "return r.length===xs.length && Object.hasOwn(r,i)===Object.hasOwn(xs,i) && r[i]===xs[i];}"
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
  const modeled = runLean("ArraySparseCases.lean", stems, keys.map(rank).join("\n"));
  const actual = [];
  for (const [n, op] of operations.entries()) {
    for (const [j, key] of keys.entries()) actual.push(["raw", n, j, observe(op, key)].join(" "));
  }
  for (const [n, stem] of stems.entries()) {
    const module = await import(pathToFileURL(stem + ".mjs"));
    const [name] = Object.keys(module);
    const implementation = module[name];
    const checked = stem + "-checked.mjs";
    writeFileSync(checked, readFileSync(stem + ".mjs", "utf8") + "\nexport { " + name + "_ensures };\n");
    const check = (await import(pathToFileURL(checked)))[name + "_ensures"];
    for (const [j, xs] of samples.entries()) {
      Object.freeze(xs);
      for (const v of [-2n, 0n, huge]) {
        for (const [k, key] of keys.entries()) {
          const a = implementation(xs, v, key);
          const own = Object.hasOwn(a, key);
          if ((key in a) !== own) throw Error("unexpected inherited numeric property");
          const ok = check(xs, v, key, a);
          actual.push([n, j, v, k, a.length, own, encode(a[key]), ok].join(" "));
        }
      }
    }
  }
  compare(actual, modeled, "sparse array mutation cases");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
