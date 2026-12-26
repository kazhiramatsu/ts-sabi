import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Only the controlled sources below are compiled and executed.
const fixtures = [
  ["pipeline", String.raw`export function weighted(xs: readonly bigint[], factor: bigint): bigint {
    return xs.filter(x => x > 0n).map(x => x * factor).reduce((a, x) => a + x, 0n);
}

function weighted_ensures(xs: readonly bigint[], factor: bigint, result: bigint): boolean {
    return result === xs.reduce((sum, v) => v > 0n ? sum + v * factor : sum, 0n);
}
`],
  ["pipelineChain", String.raw`export function adjusted(values: readonly bigint[]): bigint {
    return values.map(v => v * v).filter(x => x !== 0n)
        .map(square => square + 1n).reduce((total, x) => total + x, 0n);
}

function adjusted_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((a, v) => v * v === 0n ? a : a + v * v + 1n, 0n);
}
`],
  ["pipelineSeed", String.raw`export function clipped(values: readonly bigint[], limit: bigint): bigint {
    return values.filter(x => x < limit).map(x => limit - x)
        .reduce((total, gap) => total + gap, limit);
}

function clipped_ensures(xs: readonly bigint[], cap: bigint, result: bigint): boolean {
    return result === xs.reduce((a, v) => v < cap ? a + cap - v : a, cap);
}
`],
  ["pipelineFault", String.raw`export function wrong(xs: readonly bigint[], factor: bigint): bigint {
    return xs.filter(x => x >= 0n).map(x => x + factor).reduce((a, x) => a + x, 0n);
}

function wrong_ensures(xs: readonly bigint[], factor: bigint, result: bigint): boolean {
    return result === xs.reduce((a, x) => x > 0n ? a + x + factor : a, 0n);
}
`],
  ["pipelineSeedFault", String.raw`export function offByOne(xs: readonly bigint[]): bigint {
    return xs.map(x => x * x).reduce((a, x) => a + x, 1n);
}

function offByOne_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((a, x) => a + x * x, 0n);
}
`],
];

const chains = [
  "",
  ".map(x=>x+c)",
  ".filter(x=>x>c)",
  ".filter(x=>x!==0n).map(x=>x*c)",
  ".map(x=>x*c).filter(x=>x<0n)",
  ".map(x=>x>=c?x:-x).map(x=>x+1n)",
  ".filter(x=>x>0n&&x<c).filter(x=>x!==c)",
  ".filter(x=>x<=0n||x>c).map(x=>x*x).filter(x=>x>=c)",
  ".map(x=>x*x).map(y=>y-c).map(z=>z*z)",
  ".map(x=>x+1n).filter(v=>v>c).map(z=>-z).filter(v=>v!==0n)",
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

// Record the thrower's update as well as its index. A subsequent
// invocation, skipped invocation or wrong source array is observable.
function observe(method, xs) {
  const calls = [];
  let state = 0n;
  function visit(x, i, original) {
    if (original !== xs) throw Error("callback did not receive the source array");
    calls.push(i);
    state = state * 17n + x + BigInt(i) + BigInt(original.length);
    if (x === 0n && i > 0) throw new RangeError();
  }
  function reduce(a, x, i, original) {
    visit(x, i, original);
    return 7n * a + x + BigInt(i);
  }
  let result;
  try {
    if (method === "map") {
      result = listText(xs.map((x, i, original) => {
        visit(x, i, original);
        return 2n * x + BigInt(i);
      }));
    } else if (method === "filter") {
      result = listText(xs.filter((x, i, original) => {
        visit(x, i, original);
        return i % 2 === 0 ? undefined : x;
      }));
    } else {
      result = method === "reduce" ? xs.reduce(reduce, -5n) : xs.reduce(reduce);
    }
  } catch (e) {
    if (!(e instanceof RangeError || e instanceof TypeError)) throw e;
    result = e.name;
  }
  return [state, listText(calls), result].join(" ");
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-array-methods-"));
try {
  const empty = join(dir, "empty");
  mkdirSync(empty);
  const modules = [];
  for (const [name, text] of fixtures) {
    if (readFileSync(new URL("../arrays/" + name + ".ts", import.meta.url), "utf8") !== text) {
      throw Error("Unexpected pipeline fixture " + name);
    }
    modules.push([name, text]);
  }
  for (const [n, calls] of chains.entries()) {
    modules.push(["case" + n,
      "export function f(xs: readonly bigint[], c: bigint): bigint { return xs" + calls +
      ".reduce((a,x)=>a*2n+x,c); }" +
      "function f_ensures(xs: readonly bigint[], c: bigint, result: bigint): boolean {" +
      "return result === xs.reduce((a,v)=>a*2n+v,c); }"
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
  const modeled = runLean("ArrayMethodsCases.lean", stems);
  const actual = [];
  for (const [j, xs] of samples.entries()) {
    for (const method of ["map", "filter", "reduce", "unseeded"]) {
      actual.push([method, j, observe(method, xs)].join(" "));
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
  compare(actual, modeled, "dense array callback cases");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
