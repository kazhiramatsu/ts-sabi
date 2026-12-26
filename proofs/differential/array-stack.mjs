import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Only the controlled sources below are compiled and executed.
const fixtures = [
  ["stackReplace", String.raw`export function replaceLast(xs: readonly bigint[], c: bigint): readonly bigint[] {
    const out = [...xs];
    out.pop();
    out.push(c);
    return out;
}

function replaceLast_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === c : y === xs[i]);
}
`],
  ["stackUpdate", String.raw`export function incrementLast(xs: readonly bigint[], c: bigint): readonly bigint[] {
    const out = [...xs];
    const old = out.pop() ?? 0n;
    out.push(old + c);
    return out;
}

function incrementLast_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const prev = xs.at(-1) ?? 0n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === c + prev : y === xs[i]);
}
`],
  ["stackDouble", String.raw`export function doubleLast(xs: readonly bigint[]): readonly bigint[] {
    const out = [...xs];
    const old = out.pop() ?? -1n;
    out.push(old * 2n);
    return out;
}

function doubleLast_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const prev = xs.at(-1) ?? -1n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === prev + prev : y === xs[i]);
}
`],
  ["stackDefaultFault", String.raw`export function wrongEmpty(xs: readonly bigint[], c: bigint): readonly bigint[] {
    const out = [...xs];
    const old = out.pop() ?? 0n;
    out.push(old + c);
    return out;
}

function wrongEmpty_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const prev = xs.at(-1) ?? 1n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === prev + c : y === xs[i]);
}
`],
  ["stackUpdateFault", String.raw`export function wrongLast(xs: readonly bigint[], c: bigint): readonly bigint[] {
    const out = [...xs];
    const old = out.pop() ?? 0n;
    out.push(old + c);
    return out;
}

function wrongLast_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const prev = xs.at(-1) ?? 0n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === prev * 2n + c : y === xs[i]);
}
`],
];

const generated = [
  ["stackScaled", String.raw`export function stackScaled(xs: readonly bigint[], c: bigint): readonly bigint[] {
    const out = [...xs];
    const old = out.pop() ?? 0n;
    out.push(old * c);
    return out;
}

function stackScaled_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const prev = xs.at(-1) ?? 0n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === prev * c : y === xs[i]);
}
`],
  ["stackNeg", String.raw`export function stackNeg(xs: readonly bigint[], c: bigint): readonly bigint[] {
    const out = [...xs];
    const old = out.pop() ?? 1n;
    out.push(-old + c);
    return out;
}

function stackNeg_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const prev = xs.at(-1) ?? 1n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === prev + c : y === xs[i]);
}
`],
  ["stackNegConstant", String.raw`export function stackNegConstant(xs: readonly bigint[], c: bigint): readonly bigint[] {
    const out = [...xs];
    out.pop();
    out.push(-5n);
    return out;
}

function stackNegConstant_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === -5n : y === xs[i]);
}
`],
  ["stackChanged", String.raw`export function stackChanged(xs: readonly bigint[], c: bigint): readonly bigint[] {
    const out = [...xs];
    const old = out.pop() ?? -1n;
    out.push(old * old + c);
    return out;
}

function stackChanged_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const prev = xs.at(-1) ?? 1n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === prev * prev + c : y === xs[i]);
}
`],
  ["stackBackup", String.raw`export function stackBackup(xs: readonly bigint[]): readonly bigint[] {
    const out = [...xs];
    const old = out.pop() ?? 1n;
    out.push(old + 2n);
    return out;
}

function stackBackup_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const prev = xs.at(-1) ?? 1n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === prev * 2n : y === xs[i]);
}
`],
];

const lengths = [0, 1, 2, 3, 7, 2147483647, 2147483648, 4294967291,
  4294967292, 4294967293, 4294967294, 4294967295];
const hole = Symbol("hole");
const forms = [hole, undefined, -(2n ** 128n + 1n), null];
const max = 4294967295;

function prepare(n, last, mode) {
  const a = [];
  a.length = n;
  if (n > 1) a[0] = 42n;
  if (n > 0 && last !== hole) a[n - 1] = last;
  if ((mode === 2 || mode === 3) && Object.hasOwn(a, n - 1)) {
    Object.defineProperty(a, n - 1, { configurable: false });
  }
  if (mode === 1 || mode === 3) Object.defineProperty(a, "length", { writable: false });
  if (mode === 4) Object.preventExtensions(a);
  if (mode === 5 && Object.hasOwn(a, n - 1)) Object.defineProperty(a, n - 1, { writable: false });
  if (mode === 6) Object.defineProperty(a, max + 1, { value: 21n, writable: false, configurable: true });
  if (mode === 7) {
    a[max] = false;
    Object.preventExtensions(a);
  }
  return a;
}

const plans = [
  [null], [[]], [[undefined]], [[7n]], [[null, false]], [[5n, 6n, 7n]],
  [[5n, 6n, 7n, 8n, 9n]], [null, null], [null, [11n]], [[19n], null],
  [[7n, null], null, null], [null, null, [undefined, null]], [null, [undefined, 3n], null],
];

function encode(v) {
  if (v === undefined) return "u";
  if (v === null) return "null";
  if (typeof v === "bigint") return "i" + v;
  if (typeof v === "boolean") return "b" + v;
  if (typeof v !== "number" || !(v >= 0)) throw Error("unexpected return value");
  const view = new DataView(new ArrayBuffer(8));
  view.setFloat64(0, v);
  return "n" + view.getBigUint64(0);
}

function summary(n, j, m, plan) {
  const a = prepare(n, forms[j], m);
  let answer;
  try {
    for (const args of plan) answer = encode(args === null ? a.pop() : a.push(...args));
  } catch (error) {
    answer = error.name;
  }
  const keys = [0, 1, 2, Math.max(0, n - 2), Math.max(0, n - 1),
    n, n + 1, n + 2, n + 3, n + 4, max - 1, max, max + 1];
  const fields = keys.map(i => {
    const d = Object.getOwnPropertyDescriptor(a, i);
    return d ? [encode(d.value), d.writable, d.configurable].join(":") : "-";
  });
  const writable = Object.getOwnPropertyDescriptor(a, "length").writable;
  return [answer, a.length, writable, Object.isExtensible(a), ...fields].join(" ");
}

function rawCases() {
  const observations = [];
  for (const n of lengths) {
    for (const j of forms.keys()) {
      for (let m = 0; m < 8; ++m) {
        for (const [k, plan] of plans.entries()) {
          observations.push(["raw", n, j, m, k, summary(n, j, m, plan)].join(" "));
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

const dir = mkdtempSync(join(tmpdir(), "ts-verify-array-stack-"));
try {
  const empty = join(dir, "empty");
  mkdirSync(empty);
  const modules = [];
  for (const [name, text] of fixtures) {
    if (readFileSync(new URL("../arrays/" + name + ".ts", import.meta.url), "utf8") !== text) {
      throw Error("Unexpected stack fixture " + name);
    }
    modules.push([name, text]);
  }
  modules.push(...generated);
  const stems = modules.map(([name, text]) => {
    const stem = join(dir, name);
    writeFileSync(stem + ".ts", text);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--target", "esnext", "--module", "esnext",
    "--noEmitOnError", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", empty, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("ArrayStackCases.lean", stems);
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
  compare(actual, modeled, "array stack cases");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
