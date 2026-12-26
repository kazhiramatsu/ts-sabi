import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Only these controlled templates are compiled and executed. The third
// field of each generated case is its independently known minimum input
// length, or null if the postcondition holds for every input.
const cases = [];
const array = "readonly bigint[]";
function add(kind, type, body, post, shortest = null) {
  const params = "xs: readonly bigint[], c: bigint";
  const ts = "export function f(" + params + "): " + type + " { " + body + " }\n" +
    "function f_ensures(" + params + ", result: " + type + "): boolean { " + post + " }\n";
  cases.push({ kind, ts, shortest });
}
function query(body, test, shortest) {
  add("search", "boolean", "return " + body + ";", "return result === (" + test + ");", shortest);
}
function fold(body, test, shortest) {
  add("fold", "bigint", "return xs." + body + ";", "return result === xs." + test + ";", shortest);
}
function stack(body, test, fallback, shortest) {
  add("stack", array,
    "const out = [...xs]; const old = out.pop() ?? 0n; out.push(" + body + "); return out;",
    "const prev = xs.at(-1) ?? " + fallback + "; " +
    "return result.length === (xs.length === 0 ? 1 : xs.length) && " +
    "result.every((y, i) => i === result.length - 1 ? y === " + test + " : y === xs[i]);", shortest);
}
function edit(kind, body, test, shortest) {
  add(kind, array, "return " + body + ";", "const expected = " + test + "; " +
    "return result.length === expected.length && result.every((y, i) => y === expected[i]);", shortest);
}
function indexed(body, test, shortest) {
  add("indexed", array, "return xs.map((x, i) => " + body + ");",
    "return result.length === xs.length && result.every((y, i) => y === (" + test + "));", shortest);
}

for (let n = 0; n < 20; n++) {
  const k = n + 1;
  const r = n % 2 === 0 ? 17 + n : 123456789 + n;
  const square = BigInt(r) ** 2n + "n";
  const weight = (n % 3 + 1) + "n";
  const left = `x * x + ${weight} * c`;
  const right = `c * ${weight} + y * y`;
  query(`xs.find(x => ${left} < ${square}) !== undefined`,
    `!xs.every(y => ${square} <= ${right})`);
  query(`xs.findLastIndex(x => ${left} >= ${square}) === -1`,
    `xs.every(y => ${right} < ${square})`);
  query(`xs.some(x => x * x === ${square})`, "xs.some(y => y * y < 0n)", 1);
  query(`xs.some(x => ${left} === ${square} && x > 0n)`,
    `xs.findIndex(y => ${right} === ${square} && y > ${r}n) !== -1`, 1);
  query(`xs.every(x => x < ${r}n)`, `xs.findLast(y => y < ${r}n) !== undefined`, 0);

  fold(`filter(x => x > ${r}n).map(x => x * c).reduce((a, x) => a + x, c)`,
    `reduce((a, y) => y <= ${r}n ? a : a + y * c, c)`);
  fold(`reduce((a, x) => ${k + 1}n * a - ${k}n * c, c)`,
    "reduce((a, y) => a, c)");
  fold(`filter(x => x * x === ${square}).reduce((a, x) => a + c, 0n)`,
    "reduce((a, y) => a, 0n)", 1);
  fold(`reduce((a, x) => ${k + 1}n * a + x, 0n)`,
    `reduce((a, y) => ${k}n * a + y, 0n)`, 2);
  fold("reduce((a, x) => a, c)", `reduce((a, y) => a, c - ${k}n)`, 0);

  stack(`(old + ${k}n * c) * (old - ${k}n * c)`,
    `prev * prev - ${k * k}n * c * c`, "0n");
  stack(`old * (old - 1n) * c * (c - ${k}n)`, "prev - prev", "0n", 1);
  stack("old + c", "prev + c", `${k}n`, 0);

  edit("splice", `xs.toSpliced(${k}, 2, c * ${k}n)`,
    `[...xs.slice(0, ${k}), ${k}n * c, ...xs.slice(${k+2})]`);
  edit("splice", `xs.toSpliced(${k}, 2, c)`,
    `[...xs.slice(0, ${k}), c, ...xs.slice(${k+1})]`, k + 2);
  edit("splice", `xs.toSpliced(${k}, 2, c * c)`,
    `[...xs.slice(0, ${k}), c, ...xs.slice(${k+1})]`, 0);

  indexed(`${k}n * BigInt(i) <= ${k*k}n ? x + c : x - c`,
    `BigInt(i) > ${k}n ? xs[i] - c : xs[i] + c`);
  indexed(`${k*k}n - ${k}n * BigInt(i) === 0n ? x + c : x`, "xs[i]", k + 1);
  indexed(`x + x * c * BigInt(i) * (BigInt(i) - 1n) * ${k}n`, "xs[i]", 3);

  edit("range", `xs.toReversed().fill(c, 0, ${k}).reverse()`, `[...xs].fill(c, -${k})`);
  edit("range", `[...xs].fill(c * c, ${k})`, `[...xs].fill(c * c, ${k+1})`, k + 1);
  edit("range", `[...xs].copyWithin(${k}, 0, 1)`, "[...xs]", k + 1);
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-array-decisions-"));
const examples = [
  [[], 0n], [[0n], 1n], [[1n, -1n], -3n], [[2n, 3n, 5n, 7n, 11n], 17n],
  [[2n ** 72n, -(2n ** 90n)], 2n ** 70n],
];
const show = v => Array.isArray(v) ? "[" + v.join(",") + "]" : String(v);

try {
  const empty = join(dir, "empty");
  mkdirSync(empty);
  for (const [i, entry] of cases.entries()) {
    entry.stem = join(dir, entry.kind + i);
    writeFileSync(entry.stem + ".ts", entry.ts);
  }
  run(compiler, ["--ignoreConfig", "--strict", "--target", "esnext", "--module", "esnext",
    "--noEmitOnError", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", empty, "--outDir", dir, ...cases.map(e => e.stem + ".ts")]);
  for (const { stem } of cases) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("ArrayDecisionCases.lean", cases.flatMap(e => [e.kind, e.stem]));
  const actual = [];
  for (const [i, { stem, shortest }] of cases.entries()) {
    const source = readFileSync(stem + ".mjs", "utf8");
    const entry = stem + "-checked.mjs";
    writeFileSync(entry, source + "\nexport { f_ensures };\n");
    const { f, f_ensures } = await import(pathToFileURL(entry));
    function observe(label, xs, c) {
      const value = f(Object.freeze(xs), c);
      const ok = f_ensures(xs, c, value);
      actual.push([i, label, c, show(xs), show(value), ok].join(" "));
      return ok;
    }
    if (shortest === null) {
      actual.push(i + " accepted");
    } else {
      const line = modeled[actual.length];
      const input = /^(\d+) witness (-?\d+) \[((?:-?\d+(?:,-?\d+)*)?)\] /.exec(line);
      if (!input || Number(input[1]) !== i) throw Error("Missing witness " + line + " at " + stem);
      const xs = input[3] ? input[3].split(",").map(BigInt) : [];
      if (xs.length !== shortest) throw Error("Unexpected witness length in " + line);
      if (observe("witness", xs, BigInt(input[2]))) throw Error("Node accepted " + line);
    }
    for (const [xs, c] of examples) {
      if (!observe("example", [...xs], c) && (shortest === null || xs.length < shortest)) {
        throw Error("Unexpected failure in " + stem);
      }
    }
  }
  compare(actual, modeled, "array decision cases");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
