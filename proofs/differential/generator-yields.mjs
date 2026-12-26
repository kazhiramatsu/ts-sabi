import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Only these fixed modules are executed. Node sees the predicate through
// an extra export in a copy. Lean checks the unmodified emitted text.
const range = "x <= value && value <= x + 2n";
const same = "value === x";
function fixture(cleanup, name) {
  return [`    try {
        yield x;
        yield x + 1n;
        return x - 2n;
    } finally {
        yield ${cleanup};
    }`, range, name];
}
const programs = [
  fixture("2n + x", "yields"),
  fixture("x * x", "yieldsBroken"),
  ["try { try { yield x; throw -x; } finally { yield x + 1n; } } finally { yield x + 2n; }", range],
  ["try { return x; } finally { yield x; return x - 1n; }", same],
  ["if (x) { yield x; } return x;", same],
  ["yield x; if (x) { yield x + 1n; } else { yield x + 2n; } return x - 3n;", range],
  ["const sent = yield x; return sent;", same],
  ["return yield x;", same],
  ["yield x; yield x; yield x; return -x;", same],
  ["try { throw x - 2n; } finally { yield x; }", same],
  ["return x;", same],
  ["try { yield x; } finally { yield x + 1n; } yield x + 2n; return -x;", range],
];

function compile(dir) {
  const files = programs.map(([body, post, fixture], i) => {
    const text = "export function* values(x: bigint): Generator<bigint, bigint, bigint> {\n" + body +
      "\n}\nfunction values_yields(x: bigint, value: bigint): boolean {\n    return " + post + ";\n}\n";
    if (fixture && readFileSync(new URL("../async/" + fixture + ".ts", import.meta.url), "utf8") !== text) {
      throw Error("Unexpected generator assertion fixture " + fixture);
    }
    const path = join(dir, "yield-" + i);
    writeFileSync(path + ".ts", text);
    return path;
  });
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...files.map(path => path + ".ts")]);
  return files;
}

const object = Object.freeze({});
const symbol = Symbol("sent");
const args = [99n, object, symbol, undefined, -9n];
const inputs = [-(2n ** 128n + 1n), -2n, 0n, 1n, 2n ** 128n + 1n];
function value(v) {
  if (typeof v === "bigint") return String(v);
  if (v === undefined) return "_";
  if (v === object) return "object";
  if (v === symbol) return "symbol";
  throw Error("Unexpected value or changed identity");
}

function observe(values, test, x, label) {
  const generator = values(x);
  const replies = [];
  let reached = false, accepted = true;
  for (let i = 0; label ? i < label.length : true; i++) {
    if (i > 15) throw Error("Unexpectedly long fixed generator");
    let result;
    try {
      const method = !label || label[i] === "N" ? "next" : label[i] === "R" ? "return" : "throw";
      result = generator[method](label ? args[i] : undefined);
    } catch (e) {
      replies.push("!" + value(e));
      if (!label) break;
      continue;
    }
    if (result.done) {
      replies.push("=" + value(result.value));
      if (!label) break;
    } else {
      if (typeof result.value !== "bigint") throw Error("Expected a yielded bigint");
      const holds = test(x, result.value);
      reached = true;
      accepted &&= holds;
      replies.push("+" + value(result.value) + ":" + holds);
    }
  }
  return (label || "canonical " + (reached && accepted)) + " " + replies.join(",");
}

function sequences(n) {
  if (!n) return [""];
  return sequences(n - 1).flatMap(pre => ["N", "R", "T"].map(kind => pre + kind));
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-yields-"));
try {
  const files = compile(dir);
  const modeled = runLean("GeneratorYieldCases.lean", files);
  const actual = [];
  const histories = ["", ...sequences(5)];
  for (const [i, stem] of files.entries()) {
    const js = readFileSync(stem + ".js", "utf8");
    writeFileSync(stem + ".mjs", js + "\nexport { values_yields };\n");
    const { values, values_yields } = await import(pathToFileURL(stem + ".mjs"));
    for (const x of inputs) {
      for (const label of histories) {
        actual.push(i + " " + x + " " + observe(values, values_yields, x, label));
      }
    }
  }
  compare(actual, modeled, "compiled generator histories including per-yield assertions");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
