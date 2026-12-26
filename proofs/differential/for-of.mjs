import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

// Pinned sources only. Keep the actual array and its iterator pristine.
if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const bodies = [
  "y += v;",
  "if(v<0n) continue; y+=v;",
  "if(v===0n) break; y+=v;",
  "if(v===0n) return y; y+=v;",
  "if(v===0n) return 0n; y*=v;",
  "if(v===0n) throw y; y+=v;",
  "if(v===0n) throw v; y=y*10n+v;",
  "if(v>0n) { y++; } else { y--; }",
  "y=v>y?v:y;",
  "y+=v<0n?-v:v;",
  "y+=v; y*=2n; y-=1n;",
  "if(v===0n) continue scan; if(v<0n) break scan; y+=v*v;",
  "if(v===1n) { y+=v; continue scan; } y=y-v;",
  "if(v<0n) return v===-1n ? 7n : y; y-=v;",
];
const fixtures = [
  ["forOf", String.raw`export function positives(xs: readonly bigint[]): bigint {
    let total = 0n;
    items: for (const value of xs) {
        if (value < 0n) continue items;
        total += value;
    }
    return total;
}

function positives_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((a, v) => v >= 0n ? a + v : a, 0n);
}
`],
  ["forOfProduct", String.raw`export function product(values: readonly bigint[]): bigint {
    let acc: bigint = 1n;
    scan: for (const v of values) {
        if (v === 0n) {
            acc = 0n;
            break scan;
        }
        if (v === 1n) continue;
        acc *= v;
    }
    return acc;
}

function product_ensures(values: readonly bigint[], result: bigint): boolean {
    return result === values.reduce((a, x) => a * x, 1n);
}
`],
  ["forOfFault", String.raw`export function truncated(xs: readonly bigint[]): bigint {
    let total = 0n;
    for (const x of xs) {
        if (x === 0n) break;
        total += x;
    }
    return total;
}

function truncated_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((sum, x) => sum + x, 0n);
}
`],
];

function words(n) {
  if (!n) return [[]];
  const rest = words(n - 1);
  return [-2n, -1n, 0n, 1n, 2n].flatMap(v => rest.map(xs => [v, ...xs]));
}
const samples = [0, 1, 2, 3, 4].flatMap(words).concat([
  [2n ** 256n + 1n, -(2n ** 256n + 1n)], [0n, 2n ** 128n], [2n ** 128n, 0n, -(2n ** 128n)],
  Array(33).fill(1n), Array.from({ length: 65 }, (_, i) => BigInt(i) - 32n),
]);

function expected(name, xs) {
  if (name === "forOf") return xs.reduce((a, x) => x >= 0n ? a + x : a, 0n);
  if (name === "forOfProduct") return xs.reduce((a, x) => a * x, 1n);
  return xs.reduce((a, x) => a + x, 0n);
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-for-of-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const modules = new Map();
  for (const [name, source] of fixtures) {
    if (readFileSync(new URL("../control/" + name + ".ts", import.meta.url), "utf8") !== source) {
      throw Error("Unexpected for-of fixture " + name);
    }
    const stem = join(dir, name);
    writeFileSync(stem + ".ts", source);
    modules.set(stem, name);
  }
  for (const [i, body] of bodies.entries()) {
    const name = "case" + i;
    const stem = join(dir, name);
    writeFileSync(stem + ".ts", "export function f(xs: readonly bigint[]): bigint { let y=0n;" +
      "scan: for (const v of xs) {" + body + "} return y; }" +
      "function f_ensures(xs: readonly bigint[],r: bigint): boolean {" +
      "return r === xs.reduce((a,x)=>a+x, 0n); }");
    modules.set(stem, name);
  }
  const stems = [...modules.keys()];
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");

  const modeled = runLean("ForOfCases.lean", stems);
  const actual = [];
  for (const [stem, name] of modules) {
    const exports = Object.values(await import(pathToFileURL(stem + ".mjs")));
    if (exports.length !== 1) throw Error("Expected one exported function.");
    for (const [i, xs] of samples.entries()) {
      let value;
      let outcome;
      try {
        value = exports[0](xs);
        outcome = "return";
      } catch (e) {
        value = e;
        outcome = "throw";
      }
      if (typeof value !== "bigint") throw Error("Expected a bigint payload.");
      actual.push([stem, i, outcome, value, outcome === "return" && value === expected(name, xs)].join(" "));
    }
  }
  compare(actual, modeled, "compiled for-of cases");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
