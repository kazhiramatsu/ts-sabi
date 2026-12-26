import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Only the controlled sources below are compiled and executed.
const fixtures = [
  ["rangeDouble", String.raw`export function twice(xs: readonly bigint[]): readonly bigint[] {
    return xs.toReversed().reverse();
}

function twice_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const expected = [...xs];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
`],
  ["rangeEnds", String.raw`export function lastPair(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.toReversed().fill(c, 0, 2).reverse();
}

function lastPair_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs].fill(c, -2);
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
`],
  ["rangeShift", String.raw`export function movePair(xs: readonly bigint[]): readonly bigint[] {
    return [...xs].copyWithin(1, 0, 2);
}

function movePair_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const expected = [...xs].copyWithin(2, 1, 2).copyWithin(1, 0, 1);
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
`],
  ["rangePaint", String.raw`export function paintFour(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return [...xs].fill(c + 1n, 0, 2).copyWithin(2, 0, 2);
}

function paintFour_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs].fill(1n + c, 0, 4);
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
`],
  ["rangeOrderFault", String.raw`export function wrongOrder(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return [...xs].fill(c, 0, 1).copyWithin(1, 0, 1);
}

function wrongOrder_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs].copyWithin(1, 0, 1).fill(c, 0, 1);
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
`],
  ["rangeReverseFault", String.raw`export function wrongReverse(xs: readonly bigint[]): readonly bigint[] {
    return xs.toReversed();
}

function wrongReverse_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const expected = [...xs];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
`],
  ["rangeBoundaryFault", String.raw`export function wrongBoundary(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return [...xs].fill(c, 4294967294);
}

function wrongBoundary_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
`],
];

const lengths = [0, 1, 2, 4, 7];
const ops = [
  a => a.reverse(),
  a => a.toReversed(),
  a => a.copyWithin(1, 0, 3),
  a => a.copyWithin(0, 1, 3),
  a => a.copyWithin(-2.5, 0),
  a => a.copyWithin(4, 1, 3),
  a => a.copyWithin(1, 1),
  a => a.copyWithin(NaN, -Infinity, -1),
  a => a.copyWithin(-0, -3, Infinity),
  a => a.copyWithin(4, 5, 1),
  a => a.fill(9n),
  a => a.fill(undefined, -2),
  a => a.fill(true, 1.5, Infinity),
  a => a.fill(null, Infinity),
  a => a.fill(2n ** 90n, -Infinity, -1),
  a => a.fill(-13n, -0, NaN),
];

const longer = [
  [0, 1, 0], [2, 3, 4, 1, 0], [6, 1, 9], [1, 1, 10, 2, 0],
  [11, 1, 0, 14], [8, 3, 1, 10], [1, 0, 1, 2], [0, 0, 10, 3, 8],
];
const programs = [[], ...ops.map(m => [m]), ...ops.flatMap(x => ops.map(y => [x, y])),
  ...longer.map(indices => indices.map(i => ops[i]))];

function prepare(n, kind, mode) {
  const a = [];
  a.length = n;
  for (let i = 0; i < n; ++i) {
    if (kind === 2 && i % 2 === 0) continue;
    a[i] = kind === 1 && i % 2 === 1 ? undefined : BigInt(i) - 3n;
  }
  if (mode === 1) Object.defineProperty(a, "length", { writable: false });
  if (mode === 2 || mode === 6) {
    const k = Math.max(n - (mode === 2 ? 1 : 2), 0);
    if (Object.hasOwn(a, k)) Object.defineProperty(a, k, { configurable: false });
  }
  if (mode === 3) Object.preventExtensions(a);
  if (mode === 4 && Object.hasOwn(a, n - 1)) Object.defineProperty(a, n - 1, { writable: false });
  if (mode === 5 && Object.hasOwn(a, 0)) Object.defineProperty(a, 0, { writable: false });
  return a;
}

function encode(v) {
  if (v === undefined) return "u";
  if (v === null) return "null";
  if (typeof v === "boolean") return "b" + v;
  if (typeof v === "bigint") return "i" + v;
  throw Error("unexpected element");
}

function summary(a) {
  const cells = [];
  for (let i = 0; i < a.length; ++i) {
    const d = Object.getOwnPropertyDescriptor(a, i);
    cells.push(d ? encode(d.value) + (d.writable ? "" : "w") + (d.configurable ? "" : "c") : "-");
  }
  return [a.length, Object.getOwnPropertyDescriptor(a, "length").writable,
    Object.isExtensible(a), cells.join(",")].join(":");
}

function rawCases() {
  const cases = [];
  for (const n of lengths) {
    for (let j = 0; j < 3; ++j) {
      for (let m = 0; m < 7; ++m) {
        for (const [k, program] of programs.entries()) {
          const a = prepare(n, j, m);
          let current = a;
          let status = "ok";
          try {
            for (const step of program) current = step(current);
          } catch (error) {
            status = error.name;
          }
          cases.push(["raw", n, j, m, k, status, current === a, summary(a), summary(current)].join(" "));
        }
      }
    }
  }
  return cases;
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

const dir = mkdtempSync(join(tmpdir(), "ts-verify-array-range-"));
try {
  const empty = join(dir, "empty");
  mkdirSync(empty);
  const modules = [];
  for (const [name, text] of fixtures) {
    if (readFileSync(new URL("../arrays/" + name + ".ts", import.meta.url), "utf8") !== text) {
      throw Error("Unexpected range fixture " + name);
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
  const modeled = runLean("ArrayRangeCases.lean", stems);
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
  compare(actual, modeled, "array range cases");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
