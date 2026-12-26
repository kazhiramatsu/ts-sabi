import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Only the controlled sources below are compiled and executed.
const fixtures = [
  ["arraySome", String.raw`export function hasAbove(xs: readonly bigint[], c: bigint): boolean {
    return xs.some(x => x > c);
}

function hasAbove_ensures(xs: readonly bigint[], c: bigint, result: boolean): boolean {
    return result === !xs.every(x => x <= c);
}
`],
  ["arrayEvery", String.raw`export function nonzero(xs: readonly bigint[]): boolean {
    return xs.every(x => x !== 0n);
}

function nonzero_ensures(values: readonly bigint[], result: boolean): boolean {
    return result === (values.findIndex(v => v === 0n) === -1);
}
`],
  ["arrayFind", String.raw`export function hasRoot(values: readonly bigint[], n: bigint): boolean {
    return values.find(x => x * x === n) !== undefined;
}

function hasRoot_ensures(xs: readonly bigint[], target: bigint, result: boolean): boolean {
    return result === (xs.findLastIndex(y => target === y * y) >= 0);
}
`],
  ["arrayLastMatch", String.raw`export function allInside(xs: readonly bigint[], bound: bigint): boolean {
    return xs.findLast(x => x < -bound || x > bound) === undefined;
}

function allInside_ensures(xs: readonly bigint[], b: bigint, result: boolean): boolean {
    return result === xs.every(y => -b <= y && y <= b);
}
`],
  ["arrayQueryFault", String.raw`export function mismatch(xs: readonly bigint[], c: bigint): boolean {
    return xs.some(x => x >= c);
}

function mismatch_ensures(xs: readonly bigint[], c: bigint, result: boolean): boolean {
    return result === !xs.every(v => v <= c);
}
`],
  ["arrayEmptyFault", String.raw`export function emptyCase(xs: readonly bigint[]): boolean {
    return xs.every(x => x === 1n);
}

function emptyCase_ensures(xs: readonly bigint[], result: boolean): boolean {
    return result === xs.some(x => x === 1n);
}
`],
];

const queries = [
  "xs.some(x=>x>c)",
  "xs.every(x=>x>c)",
  "!xs.every(x=>x<=c)",
  "!xs.some(x=>x<=c)",
  "xs.find(x=>x>c)!==undefined",
  "xs.find(x=>x>c)===undefined",
  "xs.findLast(x=>x>c)!==undefined",
  "xs.findLast(x=>x>c)===undefined",
  ...["findIndex", "findLastIndex"].flatMap(m =>
    [">=0", "<0", "===-1", "!==-1"].map(check => "xs." + m + "(x=>x>c)" + check)),
  "!(xs.findLastIndex(x=>x>=c)===-1)",
  "xs.findIndex(x=>x*c>0n&&x+c>0n)>=0",
  "xs.find(x=>x>c?x===1n:x===0n)!==undefined",
  "xs.some(x=>x>c||x< -c)",
];

function words(n) {
  if (!n) return [[]];
  const rest = words(n - 1);
  return [-1n, 0n, 1n].flatMap(v => rest.map(xs => [v, ...xs]));
}

const huge = 2n ** 170n + 1n;
const samples = [0, 1, 2, 3, 4].flatMap(words).concat([
  [huge, -huge], [0n, 2n ** 90n, 3n, -(2n ** 90n)], Array(21).fill(7n),
  Array.from({ length: 35 }, (_, j) => BigInt(j - 17)),
]);

function listText(xs) {
  return "[" + xs.join(",") + "]";
}

// Distinguish the direction, visited prefix, falsey coercions, original
// index, array identity and effects of the final call before an exception.
function observe(method, mode, xs) {
  const calls = [];
  let state = 0n;
  function callback(x, i, original) {
    if (original !== xs) throw Error("callback did not receive its source");
    calls.push(i);
    state = state * 17n + x + BigInt(i) + BigInt(original.length);
    if (mode === 0) {
      if (x === 0n && i > 0) throw new RangeError();
      return i % 3 === 0 ? undefined : x;
    }
    if (x === -1n && i % 2 === 0) throw new TypeError();
    return [NaN, -0, 1n, undefined][i % 4];
  }
  let result;
  try {
    result = String(xs[method](callback));
  } catch (e) {
    if (!(e instanceof RangeError || e instanceof TypeError)) throw e;
    result = e.name;
  }
  return [state, listText(calls), result].join(" ");
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-array-search-"));
try {
  const empty = join(dir, "empty");
  mkdirSync(empty);
  const modules = [];
  for (const [name, text] of fixtures) {
    if (readFileSync(new URL("../arrays/" + name + ".ts", import.meta.url), "utf8") !== text) {
      throw Error("Unexpected array search fixture " + name);
    }
    modules.push([name, text]);
  }
  for (const [n, expr] of queries.entries()) {
    modules.push(["case" + n,
      "export function f(xs: readonly bigint[], c: bigint): boolean { return " + expr + "; }" +
      "function f_ensures(xs: readonly bigint[], c: bigint, result: boolean): boolean {" +
      "return result === xs.some(x=>x>c); }"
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
  const modeled = runLean("ArraySearchCases.lean", stems);
  const actual = [];
  for (const [j, xs] of samples.entries()) {
    for (const mode of [0, 1]) {
      for (const method of ["every", "some", "find", "findIndex", "findLast", "findLastIndex"]) {
        actual.push([method, j, mode, observe(method, mode, xs)].join(" "));
      }
    }
  }
  for (const [n, stem] of stems.entries()) {
    const module = await import(pathToFileURL(stem + ".mjs"));
    const [name] = Object.keys(module);
    const implementation = module[name];
    const checked = stem + "-checked.mjs";
    writeFileSync(checked, readFileSync(stem + ".mjs", "utf8") + "\nexport { " + name + "_ensures };\n");
    const check = (await import(pathToFileURL(checked)))[name + "_ensures"];
    for (const [j, xs] of samples.entries()) {
      const captures = implementation.length === 2 ? [-3n, 0n, 1n, 2n, 2n ** 80n] : [0n];
      for (const c of captures) {
        const args = implementation.length === 2 ? [xs, c] : [xs];
        const value = implementation(...args);
        const post = check(...args, value);
        actual.push([n, j, c, value, post].join(" "));
      }
    }
  }
  compare(actual, modeled, "dense array search cases");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
