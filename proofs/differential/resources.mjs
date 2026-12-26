import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
if (typeof Symbol.asyncDispose !== "symbol" || typeof SuppressedError !== "function") {
  throw Error("This check requires native await using, Symbol.asyncDispose and SuppressedError.");
}

// Compile fixed text only, and check the named source files for drift.
const normal = `export async function use(x: bigint): Promise<bigint> {
    let log = x;
    {
        using a = { [Symbol.dispose]() { log = log * 10n + 1n; } };
        await using b = { async [Symbol.asyncDispose]() { log = log * 10n + 2n; } };
        await using c = { [Symbol.dispose]() { log = log * 10n + 3n; } };
    }
    return log;
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === 1000n * x + 321n;
}`;
const nested = `export async function use(x: bigint): Promise<bigint> {
    let log = x;
    try {
        using a = { [Symbol.dispose]() { log = log * 10n + 1n; throw x + 1n; } };
        await using b = { async [Symbol.asyncDispose]() { log = log * 10n + 2n; throw x + 2n; } };
        throw x;
    } catch (e) {
        if (e instanceof SuppressedError && e.suppressed instanceof SuppressedError && !(e.suppressed.suppressed instanceof SuppressedError)) {
            return log + e.error * 100n + e.suppressed.error * 10n + e.suppressed.suppressed;
        }
        throw e;
    }
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === 211n * x + 141n;
}`;
const sync = "using a = { [Symbol.dispose]() { log = log * 10n + 1n; } };";
const asyncMethod = "await using b = { async [Symbol.asyncDispose]() { log = log * 10n + 2n; } };";
const fallback = "await using c = { [Symbol.dispose]() { log = log * 10n + 3n; } };";
const empty = "await using d = null;";
const emptyAgain = "await using e = null;";
const syncEmpty = "using f = null;";
const fails = s => s.replace("; } };", "; throw log + x; } };");
function block(lines, expected = "x") {
  return normal.slice(0, normal.indexOf(sync)) + lines.join("\n        ") +
    normal.slice(normal.indexOf(fallback) + fallback.length).replace("1000n * x + 321n", expected);
}
const programs = [
  [normal, "resources"],
  [normal.replace("321n", "123n"), "resourcesBroken"],
  [nested, "suppressed"],
  [block([sync], "10n * x + 1n")],
  [block([asyncMethod], "10n * x + 2n")],
  [block([fallback], "10n * x + 3n")],
  [block([fallback, asyncMethod, sync], "1000n * x + 123n")],
  [block([empty])],
  [block([syncEmpty])],
  [block([empty, emptyAgain])],
  [block([empty, sync, emptyAgain], "10n * x + 1n")],
  [block([sync, empty, asyncMethod], "100n * x + 21n")],
  [block([sync, asyncMethod, empty], "100n * x + 21n")],
  [block([empty, sync, fallback], "100n * x + 31n")],
  [block([sync, empty, syncEmpty], "10n * x + 1n")],
  [block([fails(sync)])],
  [block([fails(asyncMethod)])],
  [block([fails(fallback)])],
  [block([sync, fails(asyncMethod), fallback])],
  [block([fails(sync), asyncMethod, fails(fallback)])],
  [block([fails(sync), fails(asyncMethod), fails(fallback), "throw x;"])],
  [block([empty, fails(sync), "throw x * x;"])],
  [block([asyncMethod, "throw x;"])],
  [nested.replace("throw x + 1n;", "")],
  [nested.replace("throw x + 1n;", "").replace("throw x + 2n;", "")],
  [nested.replace("throw x;", fails(fallback) + " throw x;")],
  [nested.replace("async [Symbol.asyncDispose]", "[Symbol.dispose]")],
  [nested.replace("throw x + 2n;", "throw log * log;")],
];

function compile(dir) {
  const files = programs.map(([text, fixture], i) => {
    const source = text + "\n";
    if (fixture && readFileSync(new URL("../async/" + fixture + ".ts", import.meta.url), "utf8") !== source) {
      throw Error("Unexpected resource fixture " + fixture);
    }
    const stem = join(dir, "resource-" + i);
    writeFileSync(stem + ".ts", source);
    return stem;
  });
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...files.map(path => path + ".ts")]);
  return files;
}

function reason(e) {
  if (typeof e === "bigint") return String(e);
  if (!(e instanceof SuppressedError) || Object.getPrototypeOf(e) !== SuppressedError.prototype) throw e;
  for (const key of ["error", "suppressed"]) {
    const d = Object.getOwnPropertyDescriptor(e, key);
    if (!d.writable || d.enumerable || !d.configurable) throw Error("Incorrect " + key + " descriptor");
  }
  return "S(" + reason(e.error) + "," + reason(e.suppressed) + ")";
}

function instrument(js) {
  let next = 0;
  // Include the nullish registrations in the numbering. Inject an
  // identity check into each method, leaving the original module intact.
  return js.replace("function use(x)", "function use(x, mark)")
    .replace(/using (\w+) = (?:null|\{\s*(?:async )?\[Symbol\.\w+\]\(\)\s*\{)/g, (match, binding) => {
      const i = next++;
      return match.endsWith("null") ? match : match + "mark(" + i + ", this === " + binding + ");";
    });
}

async function observe(fn, post, x, traced) {
  // A marker enqueued before entry runs once ahead of the observer
  // even with no suspensions. Each additional turn counts one await.
  let ticks = 0;
  let done = false;
  function marker() {
    if (!done && ++ticks < 64) queueMicrotask(marker);
  }
  const calls = [];
  const mark = (index, same) => {
    if (!same) throw Error("Incorrect resource receiver");
    calls.push(index + "@" + ticks);
  };
  let result;
  let accepted = false;
  queueMicrotask(marker);
  try {
    const value = await (traced ? fn(x, mark) : fn(x));
    if (typeof value !== "bigint") throw Error("Expected bigint");
    result = "ok(" + value + ")";
    accepted = post(x, value);
  } catch (e) {
    result = "throw(" + reason(e) + ")";
  } finally {
    done = true;
  }
  if (ticks < 1 || ticks >= 64) throw Error("Unmeasured await count");
  return { result, accepted, turns: ticks - 1, calls: calls.join("/") || "-" };
}

const large = 2n ** 128n + 1n;
const inputs = [-large, -5n, -2n, 0n, 1n, 3n, 5n, large];
const dir = mkdtempSync(join(tmpdir(), "ts-verify-resources-"));
try {
  const files = compile(dir);
  const modeled = runLean("ResourceCases.lean", files);
  const actual = [];
  for (const [i, stem] of files.entries()) {
    const js = readFileSync(stem + ".js", "utf8");
    writeFileSync(stem + ".mjs", js + "\nexport { use_ensures };\n");
    writeFileSync(stem + "-trace.mjs", instrument(js));
    const { use, use_ensures } = await import(pathToFileURL(stem + ".mjs"));
    const { use: traced } = await import(pathToFileURL(stem + "-trace.mjs"));
    for (const x of inputs) {
      const plain = await observe(use, use_ensures, x, false);
      const { result, accepted, turns, calls } = await observe(traced, use_ensures, x, true);
      if (plain.result !== result || plain.accepted !== accepted || plain.turns !== turns) {
        throw Error("Instrumented result differs for case " + i + " and input " + x);
      }
      actual.push([i, x, result, accepted, turns, calls].join(" "));
    }
  }
  compare(actual, modeled, "compiled resource outcomes, suppression chains, receivers and await turns");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
