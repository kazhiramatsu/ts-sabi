import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// ECMA-262 (2025) §§22.2.2.4.1 and 22.2.7.2–3 treat U+10000 as one
// non-word character in Unicode mode. No search starting at zero probes
// its internal split. An offset at its low surrogate refers to that same
// character. V8 14.1 and 14.2 have accepted an empty match at the split.
// JavaScriptCore 21624 and Lean agree on the standalone minimal example
// regexp-surrogate.js. Pin both outputs so unrelated drift still fails.
const samples = [
  "0\u{10000}0", "a😀b", "0😀0", "a😀", "", "a", "ab", "😀", "a\ud800b",
  "a\udc00b", "a b", "a\nb",
];
const known = [];
function record(name, expected, observed) {
  known.push({ name, lean: name + " " + expected, node: name + " " + observed });
}
for (const i of [0, 1, 2]) record("check-" + i, "false true false", "true true true");
for (const label of ["sticky", "multi"]) {
  for (const i of [0, 1, 2, 3]) record(label + "-" + i, "false 0 true", "true 2 true");
}

// A negative dotAll lookahead cannot succeed before the end in u mode.
// The observed engines also probe the intervening low surrogate.
for (const [i, length, observed] of [[0, 4, 2], [1, 4, 2], [2, 4, 2], [3, 3, 2], [7, 2, 1]]) {
  record("ahead-" + i, "true " + length + " true", "true " + observed + " true");
}

const source = literal => "export function f(s: string, i: number): number {\n" +
  "  const r = " + literal + "; r.lastIndex = i; r.test(s); return r.lastIndex;\n}\n" +
  "function f_ensures(s: string, i: number, y: number): boolean { return 0 <= y && y <= s.length; }\n";
const programs = [
  "export function f(s: string): boolean { return /\\B/u.test(s); }\n" +
    "function f_ensures(s: string, y: boolean): boolean { return y === /\\B/.test(s); }\n",
  source("/\\B/uy"), source("/\\B/uym"), source("/(?!.)/gsu"),
];
const dir = mkdtempSync(join(tmpdir(), "ts-verify-regexp-boundary-"));
try {
  const empty = join(dir, "empty");
  mkdirSync(empty);
  const stems = programs.map((ts, i) => {
    const stem = join(dir, "case" + i);
    writeFileSync(stem + ".ts", ts);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noResolve", "--noEmitOnError", "--removeComments",
    "--target", "esnext", "--module", "esnext", "--moduleDetection", "force", "--typeRoots", empty,
    ...stems.map(stem => stem + ".ts")]);
  const modeled = runLean("RegExpBoundaryCases.lean", stems);
  const actual = [];
  for (const [k, stem] of stems.entries()) {
    const js = readFileSync(stem + ".js", "utf8") + "\nexport { f_ensures };\n";
    const { f, f_ensures } = await import("data:text/javascript;base64," + Buffer.from(js).toString("base64"));
    const label = ["check", "sticky", "multi", "ahead"][k];
    for (const [i, text] of samples.entries()) {
      const name = label + "-" + i;
      if (k === 0) {
        const got = f(text);
        actual.push([name, got, f_ensures(text, true), f_ensures(text, got)].join(" "));
      } else {
        const r = k === 1 ? /\B/uy : k === 2 ? /\B/uym : /(?!.)/gsu;
        const start = k === 3 ? 0 : 2;
        r.lastIndex = start;
        const hit = r.test(text);
        const final = f(text, start);
        if (final !== r.lastIndex) throw Error("instrumentation mismatch " + name);
        actual.push([name, hit, final, f_ensures(text, start, final)].join(" "));
      }
    }
  }
  if (actual.length !== 48 || actual.length !== modeled.length) throw Error("Unexpected case count");
  const differences = actual.map((node, i) => ({ name: node.split(" ", 1)[0], lean: modeled[i], node }))
    .filter(row => row.lean !== row.node);
  const unexpected = differences.filter(row => !known.some(k =>
    k.name === row.name && k.lean === row.lean && k.node === row.node));
  console.log(JSON.stringify({
    nodeVersion: process.version, total: actual.length, matched: actual.length - differences.length,
    differences, known, unexpected,
  }));
  if (unexpected.length) process.exitCode = 1;
} finally {
  rmSync(dir, { recursive: true, force: true });
}
