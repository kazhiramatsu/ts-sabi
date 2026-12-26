import { mkdirSync, mkdtempSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
// Run only the fixed selectors below. The type annotations on the JS side
// describe these fixtures, independently of Lean's parser and test search.
const fixtures = [
  ["choose", `export function coalesce<T, U>(x: T | undefined, y: U): T | U {
    return x ?? y;
}

export function takeBig<T extends bigint | string, U>(x: T, y: U): (T & bigint) | U {
    if (typeof x === "bigint") {
        return x;
    }
    return y;
}

export function firstTruthy<T, U>(x: T, y: U): T | U {
    return x || y;
}

export function both<T extends object, U extends object>(x: T, y: U): U {
    return x && y;
}

export function choose<T, U>(x: T, y: U): T | U {
    return x && typeof y !== "undefined" ? y : x;
}
`, [
    ["coalesce", "unknown", "unknown", "T | undefined", "U", "T | U"],
    ["takeBig", "bigint | string", "unknown", "T", "U", "(T & bigint) | U"],
    ["firstTruthy", "unknown", "unknown", "T", "U", "T | U"],
    ["both", "object", "object", "T", "U", "U"],
    ["choose", "unknown", "unknown", "T", "U", "T | U"],
  ]],
  ["chooseFault", `export function swapped<T extends string, U extends string>(x: T, y: U): T {
    if (x && y) {
        return y as unknown as T;
    }
    return x;
}

export function lost<T extends bigint, U>(x: T | undefined, y: U): T {
    return (x ?? y) as T;
}

export function overlap<T extends bigint, U extends bigint>(x: T, y: U): T & U {
    return x as unknown as T & U;
}

export function keep<T, U>(x: T, y: U): T {
    return x;
}
`, [
    ["swapped", "string", "string", "T", "U", "T"],
    ["lost", "bigint", "unknown", "T | undefined", "U", "T"],
    ["overlap", "bigint", "bigint", "T", "U", "T & U"],
    ["keep", "unknown", "unknown", "T", "U", "T"],
  ]],
];

const revoked = target => {
  const pair = Proxy.revocable(target, {});
  pair.revoke();
  return pair.proxy;
};
const samples = ["emptyText", "text", "zeroNumber", "number", "zeroBig", "big", "falsity",
  "truth", "symbol", "null", "undef", "object", "fn"];
const inputs = ["", "a", 0, 1, 0n, 1n, false, true, Symbol(), null, undefined, {}, () => {},
  NaN, -0, Infinity, -Infinity, Number.MIN_VALUE, 2n ** 180n, -(2n ** 180n),
  "\ud800", "😀", Symbol("s"), [], Object.create(null), class C {}, revoked({}), revoked(() => {})];

const second = inputs.slice(0, samples.length);
second[1] = "b";
second[2] = -0;
second[3] = -1;
second[5] = -1n;
second[8] = Symbol("alternate");
second[11] = {};
second[12] = () => {};
const ids = new Map([[inputs[8], 0], [inputs[11], 0], [inputs[12], 0], [inputs[22], 123],
  [second[8], 1], [second[11], 1], [second[12], 1]]);
for (let i = 23; i < inputs.length; i++) ids.set(inputs[i], i - 21);

function render(value) {
  if (value === null) return "null";
  if (value === undefined) return "undef";
  if (typeof value === "number") {
    if (Number.isNaN(value)) return "num NaN";
    if (Object.is(value, -0)) return "num -0";
    const bits = new DataView(new ArrayBuffer(8));
    bits.setFloat64(0, Math.abs(value));
    return "num " + (value < 0 ? "-" : "") + bits.getBigUint64(0);
  }
  if (typeof value === "bigint") return "big " + value;
  if (typeof value === "boolean") return "bool " + Number(value);
  if (typeof value === "string") {
    return ["text", value.length, ...Array.from({ length: value.length }, (_, i) => value.charCodeAt(i))].join(" ");
  }
  if (!ids.has(value)) throw Error("Unexpected fresh identity");
  return typeof value + " " + ids.get(value);
}

function contains(type, value, t, u) {
  return type.split(" | ").some(part => {
    if (part === "T") return t;
    if (part === "U") return u;
    if (part === "(T & bigint)") return t && typeof value === "bigint";
    if (part === "T & U") return t && u;
    if (part === "unknown") return true;
    if (part === "object") return value !== null && ["object", "function"].includes(typeof value);
    if (!["string", "bigint", "undefined"].includes(part)) throw Error("Unrecognized type " + part);
    return typeof value === part;
  });
}

function call(fn, x, y) {
  const out = fn(x, y);
  if (!Object.is(out, x) && !Object.is(out, y)) throw Error("Result differs from both inputs");
  if (!Object.is(out, fn(x, y))) throw Error("Inconsistent result on repeated call");
  return out;
}

async function inspect(path, declarations, actual) {
  const stem = basename(path);
  const mod = await import(pathToFileURL(path + ".mjs"));
  if (Object.keys(mod).length !== declarations.length) throw Error("Unexpected export count");
  const reports = [];
  let all = true;
  for (const [name, boundT, boundU, argX, argY, result] of declarations) {
    const fn = mod[name];
    if (typeof fn !== "function" || fn.length !== 2) throw Error("Invalid export");
    const lines = [];
    let status = "ok";
    for (const [i, a] of samples.entries()) {
      for (const [j, b] of samples.entries()) {
        const x = inputs[i], y = second[j];
        const out = call(fn, x, y);
        const t = !contains(argX, x, false, false);
        const u = !contains(argY, y, false, false);
        const first = (!t || contains(boundT, x, false, false)) && contains(argX, x, t, false);
        const last = (!u || contains(boundU, y, false, false)) && contains(argY, y, false, u);
        const holds = contains(result, out, t && Object.is(x, out), u && Object.is(y, out));
        lines.push([stem, name, a, b, t, u, first, last, holds, render(out)].join(" "));
        if (first && last && !holds && status === "ok") {
          status = [a, b, t, u, render(out)].join(" ");
          all = false;
        }
      }
    }
    for (const [i, x] of inputs.entries()) {
      for (const [j, y] of inputs.entries()) {
        lines.push([stem, name, "pair", i, j, render(call(fn, x, y))].join(" "));
      }
    }
    reports.push([stem, name, status].join(" "), ...lines);
  }
  actual.push([stem, declarations.length, all].join(" "), ...reports);
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-generic-pairs-"));
try {
  const types = join(dir, "empty");
  mkdirSync(types);
  const stems = fixtures.map(([name, source]) => {
    const path = join(dir, name);
    writeFileSync(path + ".ts", source);
    return path;
  });
  run(compiler, ["--ignoreConfig", "--singleThreaded", "--strict", "--noEmitOnError",
    "--target", "esnext", "--module", "esnext", "--moduleDetection", "force", "--noResolve",
    "--removeComments", "--typeRoots", types, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("GenericPairCases.lean", stems);
  const actual = [];
  for (const [i, stem] of stems.entries()) await inspect(stem, fixtures[i][2], actual);
  compare(actual, modeled, "generic pair observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
