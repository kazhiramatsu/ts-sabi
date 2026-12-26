import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Only the controlled sources below are compiled and executed.
const fixtures = [
  ["spliceReplace", String.raw`export function replaceTwo(xs: readonly bigint[], c: bigint): readonly bigint[] {
    const out = [...xs];
    out.splice(1, 2, c + 1n);
    return out;
}

function replaceTwo_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 1), 1n + c, ...xs.slice(3)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
`],
  ["splicePair", String.raw`export function changePair(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.toSpliced(2, 2, -c, c * 2n);
}

function changePair_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 2), -c, c + c, ...xs.slice(4)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
`],
  ["spliceDelete", String.raw`export function removeFirst(xs: readonly bigint[]): readonly bigint[] {
    const out = [...xs];
    out.splice(0, 3);
    return out;
}

function removeFirst_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 0), ...xs.slice(3)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
`],
  ["spliceIdentity", String.raw`export function identity(xs: readonly bigint[]): readonly bigint[] {
    return xs.toSpliced(1, 0);
}

function identity_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 3), ...xs.slice(3)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
`],
  ["spliceValueFault", String.raw`export function badValue(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.toSpliced(1, 2, c);
}

function badValue_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 1), c + 1n, ...xs.slice(3)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
`],
  ["spliceStartFault", String.raw`export function badStart(xs: readonly bigint[]): readonly bigint[] {
    const out = [...xs];
    out.splice(0, 1);
    return out;
}

function badStart_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 1), ...xs.slice(2)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
`],
  ["spliceCountFault", String.raw`export function badCount(xs: readonly bigint[]): readonly bigint[] {
    return xs.toSpliced(0, 2);
}

function badCount_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 0), ...xs.slice(1)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
`],
];

const max = 4294967295;
const lengths = [0, 1, 2, 4, 7, max];
const inputs = [[]];
for (const x of [undefined, -Infinity, -2.5, -1, -0, 1.5, 3, Infinity]) {
  inputs.push([x]);
  for (const y of [undefined, -1, 0, 1, 2.5, Infinity]) {
    for (const values of [[], [7n], [undefined, 9n]]) inputs.push([x, y, ...values]);
  }
}
// All large-array cases exceed the array length limit, so a copying
// call fails before allocation and the mutating call touches just a few keys.
const excess = [[-1, 0, 7n], [-3, 1, undefined, 9n], [Infinity, 0, 12n, 13n]];

function prepare(n, kind, mode) {
  const a = [];
  a.length = n;
  for (let i = Math.max(n - 7, 0); i < n; ++i) {
    if (kind === 2 && i % 2 === 0) continue;
    a[i] = kind === 1 && i % 2 === 1 ? undefined : BigInt(i) - 3n;
  }
  if (mode === 1) Object.defineProperty(a, "length", { writable: false });
  if (mode === 2 || mode === 5) {
    const k = Math.max(n - (mode === 2 ? 1 : 2), 0);
    if (Object.hasOwn(a, k)) Object.defineProperty(a, k, { configurable: false });
  }
  if (mode === 3) Object.preventExtensions(a);
  if (mode === 4 && Object.hasOwn(a, n - 1)) Object.defineProperty(a, n - 1, { writable: false });
  return a;
}

function summary(a) {
  const cells = [];
  const start = a.length > 20 ? max - 5 : 0;
  const end = a.length > 20 ? max + 2 : a.length;
  for (let i = start; i <= end; ++i) {
    const d = Object.getOwnPropertyDescriptor(a, i);
    if (!d) cells.push("-");
    else {
      const label = d.value === undefined ? "u" : "i" + d.value;
      cells.push(label + (d.writable ? "" : "w") + (d.configurable ? "" : "c"));
    }
  }
  return [a.length, Object.getOwnPropertyDescriptor(a, "length").writable,
    Object.isExtensible(a), cells.join(",")].join(":");
}

function observe(n, j, m, k, kind, args) {
  const a = prepare(n, j, m);
  let result;
  try {
    result = summary(kind === "s" ? a.splice(...args) : a.toSpliced(...args));
  } catch (error) {
    result = error.name;
  }
  return [kind, n, j, m, k, summary(a), result].join(" ");
}

function rawCases() {
  const observations = [];
  for (const n of lengths) {
    const cases = n === max ? excess : inputs;
    for (let j = 0; j < 3; ++j) {
      for (let m = 0; m < 6; ++m) {
        for (const [k, args] of cases.entries()) {
          observations.push(observe(n, j, m, k, "s", args));
          observations.push(observe(n, j, m, k, "t", args));
        }
      }
    }
  }
  return observations;
}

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

const dir = mkdtempSync(join(tmpdir(), "ts-verify-array-splice-"));
try {
  const empty = join(dir, "empty");
  mkdirSync(empty);
  const modules = [];
  for (const [name, text] of fixtures) {
    if (readFileSync(new URL("../arrays/" + name + ".ts", import.meta.url), "utf8") !== text) {
      throw Error("Unexpected splice fixture " + name);
    }
    modules.push([name, text]);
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
  const modeled = runLean("ArraySpliceCases.lean", stems);
  const actual = rawCases();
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
        const before = listText(xs);
        const value = implementation(...args);
        if (value === xs || before !== listText(xs)) throw Error("source was modified");
        // Test the postcondition independently on shorter, longer and
        // element-corrupted arrays as well as the actual return value.
        const changed = value.map((x, i) => i + 1 === value.length ? x + 1n : x);
        const posts = [value, value.slice(0, -1), [...value, 0n], changed]
          .map(ys => check(...args, ys));
        actual.push([n, j, c, listText(value), ...posts].join(" "));
      }
    }
  }
  compare(actual, modeled, "array splice cases");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
