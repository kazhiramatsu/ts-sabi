import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Only these exact, controlled sources and generated edits run in Node.
const fixtures = [
  ["forEachFill", String.raw`export function fillFuture(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out[3] = value;
    delete out[2];
    out[1] = 7n;
    out.forEach((x, j) => {
        if (j === 1) {
            out[2] = value;
        }
        if (j === 2) {
            delete out[3];
        }
        if (j === 3) {
            out[4] = value;
        }
    });
    return out;
}

function fillFuture_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === (xs.length < 4 ? 4 : xs.length) &&
        Object.hasOwn(result, i) === (i === 1 || i === 2 || (i !== 3 && Object.hasOwn(xs, i))) &&
        result[i] === (i === 1 ? 7n : i === 2 ? value : i === 3 ? undefined : xs[i]);
}
`],
  ["forEachSnapshot", String.raw`export function snapshot(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out.length = 2;
    out[0] = value;
    delete out[1];
    out.forEach((x, j) => {
        if (j === 0) {
            out[1] = undefined;
        }
        if (j === 1) {
            out[2] = value;
        }
        if (j === 2) {
            out[3] = 8n;
        }
    });
    return out;
}

function snapshot_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === 3 &&
        Object.hasOwn(result, i) === (i === 0 || i === 1 || i === 2) &&
        result[i] === (i === 0 || i === 2 ? value : undefined);
}
`],
  ["forEachShrink", String.raw`export function stopEarly(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out[0] = value;
    out[2] = 5n;
    out.forEach((x, j) => {
        if (j === 0) {
            out.length = 1;
        }
        if (j === 2) {
            out[3] = 7n;
        }
    });
    return out;
}

function stopEarly_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === 1 &&
        Object.hasOwn(result, i) === (i === 0) &&
        result[i] === (i === 0 ? value : undefined);
}
`],
  ["forEachEmpty", String.raw`export function emptySafe(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out.forEach((x, j) => {
        if (j === 0) {
            out[0] = value;
        }
    });
    return out;
}

function emptySafe_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === xs.length &&
        Object.hasOwn(result, i) === Object.hasOwn(xs, i) &&
        result[i] === (i === 0 && Object.hasOwn(xs, i) ? value : xs[i]);
}
`],
  ["forEachFault", String.raw`export function lateWrite(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out.length = 1;
    out[0] = value;
    out.forEach((x, j) => {
        if (j === 0) {
            out[1] = value;
        }
        if (j === 1) {
            out[2] = value;
        }
    });
    return out;
}

function lateWrite_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === 3 &&
        Object.hasOwn(result, i) === (i === 0 || i === 1 || i === 2) &&
        result[i] === (i === 0 || i === 1 || i === 2 ? value : undefined);
}
`],
  ["forEachHoleFault", String.raw`export function skipHole(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out.length = 2;
    out[0] = value;
    out[1] = 2n;
    out.forEach((x, j) => {
        if (j === 0) {
            delete out[1];
        }
        if (j === 1) {
            out[0] = 0n;
        }
    });
    return out;
}

function skipHole_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === 2 &&
        Object.hasOwn(result, i) === (i === 0) &&
        result[i] === (i === 0 ? 0n : undefined);
}
`],
];

// A branch can make a later one reachable, make it disappear, or
// create an element beyond the captured initial length.
const edits = [
  ["", [[0, "out[1]=v;"], [1, "delete out[2];"], [2, "out[0]=v;"]]],
  ["out.length=3;", [[0, "out[1]=undefined;"], [1, "out.length=1;"], [2, "out[3]=7n;"]]],
  ["delete out[0];", [[0, "out.length=0;"], [1, "out[2]=v;"]]],
  ["out[0]=v;", [[0, "out[4294967295]=v;"], [4294967295, "delete out[0];"]]],
  ["out[7]=v;", [[1, "out.length=0;out[4]=3n;"], [2, "out[1]=v;"], [4, "delete out[4];"]]],
  ["out.length=9;", [[1, "out[3]=v;"], [3, "out[5]=9n;"], [5, "out[7]=-7n;"]]],
  ["out[0]=v;", [[0, "delete out[0];out[2]=v;"], [2, "delete out[2];out[0]=v;"]]],
  ["out.length=0;", [[0, "out[0]=undefined;"]]],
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

const dir = mkdtempSync(join(tmpdir(), "ts-verify-array-foreach-"));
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
  for (const [n, [before, events]] of edits.entries()) {
    const body = events.map(([n, code]) => "if(j===" + n + "){" + code + "}").join("");
    modules.push(["case" + n,
      "export function f(xs: readonly bigint[],v: bigint,i: number): (bigint | undefined)[]{" +
      "const out: (bigint | undefined)[]=[...xs];" + before + "out.forEach((x,j)=>{" + body + "});return out;}" +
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
  const modeled = runLean("ArrayForEachCases.lean", stems, keys.map(rank).join("\n"));
  const actual = [];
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
  compare(actual, modeled, "guarded forEach source cases");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
