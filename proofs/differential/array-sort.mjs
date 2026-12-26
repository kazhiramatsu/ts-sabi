import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Only the controlled sources below are compiled and executed.
const fixtures = [
  ["sortAscending", String.raw`export function ascending(xs: readonly bigint[]): readonly bigint[] {
    return xs.toSorted((a, b) => a < b ? -1 : a > b ? 1 : 0);
}

function ascending_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length
        && result.every((x, i) => result.every((y, j) => i >= j || x <= y))
        && xs.every(value => xs.filter(v => v === value).length === result.filter(v => v === value).length);
}
`],
  ["sortDescending", String.raw`export function descending(xs: readonly bigint[]): readonly bigint[] {
    return [...xs].sort((a, b) => a < b ? 1 : a > b ? -1 : 0);
}

function descending_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length
        && result.every((x, i) => result.every((y, j) => i >= j || -x <= -y))
        && xs.every(value => xs.filter(v => v === value).length === result.filter(v => v === value).length);
}
`],
  ["sortSquared", String.raw`export function bySquare(xs: readonly bigint[]): readonly bigint[] {
    return [...xs].sort((a, b) => a * a < b * b ? -1 : a * a > b * b ? 1 : 0);
}

function bySquare_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length
        && result.every((x, i) => result.every((y, j) => i >= j || x * x <= y * y))
        && xs.every(value => xs.filter(v => v === value).length === result.filter(v => v === value).length);
}
`],
  ["sortCapture", String.raw`export function byScale(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.toSorted((a, b) => a * c + 1n < b * c + 1n ? 1 : a * c + 1n > b * c + 1n ? -1 : 0);
}

function byScale_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    return result.length === xs.length
        && result.every((x, i) => result.every((y, j) => i >= j || x * c >= y * c))
        && xs.every(value => xs.filter(v => v === value).length === result.filter(v => v === value).length);
}
`],
  ["sortDirectionFault", String.raw`export function wrongDirection(xs: readonly bigint[]): readonly bigint[] {
    return xs.toSorted((a, b) => a < b ? -1 : a > b ? 1 : 0);
}

function wrongDirection_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length
        && result.every((x, i) => result.every((y, j) => i >= j || x >= y))
        && xs.every(value => xs.filter(v => v === value).length === result.filter(v => v === value).length);
}
`],
  ["sortTiesFault", String.raw`export function wrongTies(xs: readonly bigint[]): readonly bigint[] {
    return [...xs].sort((a, b) => a * a < b * b ? -1 : a * a > b * b ? 1 : 0);
}

function wrongTies_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length
        && result.every((x, i) => result.every((y, j) => i >= j || x <= y))
        && xs.every(value => xs.filter(v => v === value).length === result.filter(v => v === value).length);
}
`],
];

const keys = [
  ["v", "v", false, true],
  ["(v - c) * (v - c)", "v", false, false],
  ["v * v", "v * v", true, true],
  ["v * c", "v + c", false, false],
  ["c", "c", true, false],
  ["c - v", "v", false, true],
];

function words(n) {
  if (!n) return [[]];
  const rest = words(n - 1);
  return [-1n, 0n, 1n].flatMap(v => rest.map(xs => [v, ...xs]));
}

const huge = 2n ** 170n + 1n;
const samples = [0, 1, 2, 3, 4].flatMap(words).concat([
  [huge, -huge], [0n, 2n ** 90n, 3n, -(2n ** 90n)], [2n, -2n, 1n, -1n, 2n, 0n],
  Array.from({ length: 17 }, (_, j) => BigInt(j * 11 % 9 - 4)),
]);

function listText(xs) {
  return "[" + xs.join(",") + "]";
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-array-sort-"));
try {
  const empty = join(dir, "empty");
  mkdirSync(empty);
  const modules = [];
  for (const [name, text] of fixtures) {
    if (readFileSync(new URL("../arrays/" + name + ".ts", import.meta.url), "utf8") !== text) {
      throw Error("Unexpected sort fixture " + name);
    }
    modules.push([name, text]);
  }
  for (const [key, expected, descending, descPost] of keys) {
    const a = key.replaceAll("v", "a");
    const b = key.replaceAll("v", "b");
    const x = expected.replaceAll("v", "x");
    const y = expected.replaceAll("v", "y");
    const sign = descending ? 1 : -1;
    for (const method of ["xs.toSorted", "[...xs].sort"]) {
      modules.push(["case" + modules.length,
        `export function f(xs: readonly bigint[], c: bigint): readonly bigint[] {
            return ${method}((a,b) => ${a} < ${b} ? ${sign} : ${a} > ${b} ? ${-sign} : 0);
         }
         function f_ensures(xs: readonly bigint[], c: bigint, r: readonly bigint[]): boolean {
            return r.length === xs.length &&
              r.every((x,i) => r.every((y,j) => i >= j || ${x} ${descPost ? ">=" : "<="} ${y})) &&
              xs.every(v => xs.filter(w => w === v).length === r.filter(z => z === v).length);
         }`]);
    }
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
  const modeled = runLean("ArraySortCases.lean", stems);
  const actual = [];
  for (const [n, stem] of stems.entries()) {
    const module = await import(pathToFileURL(stem + ".mjs"));
    const [name] = Object.keys(module);
    const implementation = module[name];
    const checked = stem + "-checked.mjs";
    writeFileSync(checked, readFileSync(stem + ".mjs", "utf8") + "\nexport { " + name + "_ensures };\n");
    const check = (await import(pathToFileURL(checked)))[name + "_ensures"];
    const direct = stem + "-direct.mjs";
    const emitted = readFileSync(stem + ".mjs", "utf8");
    writeFileSync(direct, emitted.replace(/(?:xs\.toSorted|\[\.\.\.xs\]\.sort)\(/, "xs.sort("));
    const inPlace = (await import(pathToFileURL(direct)))[name];
    for (const [j, xs] of samples.entries()) {
      const captures = implementation.length === 2 ? [-3n, 0n, 1n, 2n, 2n ** 80n] : [0n];
      for (const c of captures) {
        const args = implementation.length === 2 ? [xs, c] : [xs];
        const before = xs.slice();
        const value = implementation(...args);
        const mutated = before.slice();
        const result = inPlace(mutated, c);
        if (value === xs || listText(before) !== listText(xs) || mutated !== result ||
            listText(mutated) !== listText(value)) {
          throw Error("incorrect identity or mutation in " + stem);
        }
        // Test the postcondition independently on shorter, longer and
        // element-corrupted arrays as well as the actual return value.
        const changed = value.map((x, i) => i + 1 === value.length ? x + 1n : x);
        const posts = [value, value.slice(0, -1), [...value, 0n], changed, value.slice().reverse()]
          .map(ys => check(...args, ys));
        actual.push([n, j, c, listText(value), ...posts].join(" "));
      }
    }
  }
  compare(actual, modeled, "array sort cases");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
