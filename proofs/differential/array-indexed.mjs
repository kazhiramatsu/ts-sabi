import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Only the controlled sources below are compiled and executed.
const fixtures = [
  ["indexedMap", String.raw`export function indexed(xs: readonly bigint[], delta: bigint): readonly bigint[] {
    return xs.map((x, i) => x + BigInt(i) + delta);
}

function indexed_ensures(xs: readonly bigint[], delta: bigint, result: readonly bigint[]): boolean {
    return result.length === xs.length && result.every((y, i) => y === xs[i] + BigInt(i) + delta);
}
`],
  ["indexedChain", String.raw`export function scale(values: readonly bigint[]): readonly bigint[] {
    return values.map((x, i) => x - BigInt(i)).map(x => x * 2n).map((x, i) => x + BigInt(i));
}

function scale_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length && result.every((v, j) => v === 2n * xs[j] - BigInt(j));
}
`],
  ["indexedBranch", String.raw`export function clip(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.map((v, i) => BigInt(i) < c ? -v : v);
}

function clip_ensures(values: readonly bigint[], n: bigint, ys: readonly bigint[]): boolean {
    return ys.length === values.length && ys.every((y, i) => y === (BigInt(i) >= n ? values[i] : -values[i]));
}
`],
  ["indexedFault", String.raw`export function omitIndex(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.map(v => v + c);
}

function omitIndex_ensures(xs: readonly bigint[], c: bigint, ys: readonly bigint[]): boolean {
    return ys.length === xs.length && ys.every((y, i) => y === xs[i] + c + BigInt(i));
}
`],
  ["indexedOrderFault", String.raw`export function offset(xs: readonly bigint[]): readonly bigint[] {
    return xs.map((v, i) => v + BigInt(i)).map(v => v * 2n);
}

function offset_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length && result.every((v, i) => v === xs[i] * 2n + BigInt(i));
}
`],
];

const chains = [
  ".map(x=>x)",
  ".map((x,i)=>x+BigInt(i)+c)",
  ".map((x,i)=>BigInt(i)+c+x)",
  ".map((x,i)=>BigInt(i)*c+x)",
  ".map((x,i)=>x-BigInt(i)).map(y=>y+c)",
  ".map((x,i)=>x+BigInt(i)).map(y=>y+c)",
  ".map((x,i)=>x*c).map((y,j)=>BigInt(j)+y)",
  ".map((x,i)=>BigInt(i)<c?-x:x)",
  ".map((x,i)=>x<BigInt(i)?c:x+BigInt(i))",
  ".map((x,i)=>x===c?BigInt(i):x).map((v,k)=>v+c)",
  ".map(x=>x*x).map((x,i)=>x+BigInt(i)).map(x=>x*c)",
  ".map((v,n)=>v-2n*BigInt(n)).map((v,i)=>v+3n*BigInt(i)+c)",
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

const dir = mkdtempSync(join(tmpdir(), "ts-verify-array-indexed-"));
try {
  const empty = join(dir, "empty");
  mkdirSync(empty);
  const modules = [];
  for (const [name, text] of fixtures) {
    if (readFileSync(new URL("../arrays/" + name + ".ts", import.meta.url), "utf8") !== text) {
      throw Error("Unexpected indexed map fixture " + name);
    }
    modules.push([name, text]);
  }
  for (const [n, calls] of chains.entries()) {
    modules.push(["case" + n,
      "export function f(xs: readonly bigint[], c: bigint): readonly bigint[] { return xs" +
      calls + "; } function f_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {" +
      "return result.length === xs.length && result.every((y,j)=>y===xs[j]+BigInt(j)+c); }"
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
  const modeled = runLean("ArrayIndexedCases.lean", stems);
  const actual = [];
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
        // Test the postcondition independently on shorter, longer and
        // element-corrupted arrays as well as the actual return value.
        const changed = value.map((x, i) => i + 1 === value.length ? x + 1n : x);
        const posts = [value, value.slice(0, -1), [...value, 0n], changed]
          .map(ys => check(...args, ys));
        actual.push([n, j, c, listText(value), ...posts].join(" "));
      }
    }
  }
  compare(actual, modeled, "indexed array map cases");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
