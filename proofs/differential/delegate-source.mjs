import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Only fixed TypeScript literals are compiled and executed.
const header = "export function* relay(xs: Iterable<bigint, bigint, bigint>): Generator<bigint, bigint, bigint> {";
const fixture = header + `
    try {
        const last = yield* xs;
        yield last;
        return last;
    } finally {
        yield -1n;
    }
}
`;
if (readFileSync(new URL("../async/delegate.ts", import.meta.url), "utf8") !== fixture) {
  throw Error("Unexpected delegation fixture.");
}
const programs = [fixture, ...[
  "return yield* xs;",
  "yield* xs; return 77n;",
  "const a = yield* xs; if (a) { yield a; } return -5n;",
  "try { return yield* xs; } catch { return -2n; } finally { yield 8n; }",
  "const a = yield* xs; const b = yield* xs; yield a; return b;",
  "yield 7n; const a = yield* xs; return yield a;",
].map(body => header + " " + body + " }\n")];

function compile(dir) {
  const paths = programs.map((program, i) => {
    const stem = join(dir, "relay-" + i);
    writeFileSync(stem + ".ts", program);
    return stem;
  });
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...paths.map(path => path + ".ts")]);
  for (const stem of paths) renameSync(stem + ".js", stem + ".mjs");
  return paths;
}

const object = Object.freeze({});
const symbol = Symbol("sent");
const args = [99n, object, undefined, -9n, symbol];
const modes = ["relay", "absent", "close", "closeError", "pauseReturn", "pauseThrow", "done"];

function value(v) {
  if (typeof v === "bigint") return String(v);
  if (v === undefined) return "_";
  if (v === object) return "object";
  if (v === symbol) return "symbol";
  throw Error("Unexpected value or changed identity");
}

function observe(relay, mode, final, label) {
  const trace = [];
  const shared = Object.freeze({ done: false, value: final });
  const completed = Object.freeze({ done: true, value: final });
  function log(self, method, args) {
    const id = self === source ? 1 : self === it ? 2 : 0;
    trace.push(id + "." + method + "(" + args.map(value).join(",") + ")");
  }
  const source = {
    [Symbol.iterator](...args) { log(this, 20, args); return it; },
  };
  const it = {
    next(...args) {
      log(this, 21, args);
      return mode === "done" || args[0] !== undefined ? completed : shared;
    },
    return(...args) {
      log(this, 22, args);
      if (!args.length && mode === "closeError") throw -911n;
      return mode === "pauseReturn" ? shared : completed;
    },
    throw(...args) {
      log(this, 23, args);
      return mode === "pauseThrow" ? shared : completed;
    },
  };
  if (["absent", "close", "closeError"].includes(mode)) delete it.throw;
  if (mode === "absent") delete it.return;
  const generator = relay(source);
  const replies = [...label].map((kind, i) => {
    let result;
    try {
      const key = kind === "N" ? "next" : kind === "R" ? "return" : "throw";
      result = generator[key](args[i]);
    } catch (e) {
      return e instanceof TypeError ? "TypeError" : "!" + value(e);
    }
    if (result === shared) return "shared";
    if (result === completed || typeof result.done !== "boolean" || !Object.hasOwn(result, "value")) {
      throw Error("Expected a fresh outer iterator result");
    }
    return (result.done ? "=" : "+") + value(result.value);
  });
  return [mode, value(final), label, replies.join(","), trace.join(",") || "-"].join(" ");
}

function sequences(n) {
  if (!n) return [""];
  return sequences(n - 1).flatMap(pre => ["N", "R", "T"].map(kind => pre + kind));
}

const all = sequences(5);
const opened = sequences(4).map(tail => "N" + tail);
const dir = mkdtempSync(join(tmpdir(), "ts-verify-delegation-"));
try {
  const files = compile(dir);
  const modeled = runLean("DelegateSourceCases.lean", files);
  const actual = [];
  for (const [id, stem] of files.entries()) {
    const { relay } = await import(pathToFileURL(stem + ".mjs"));
    for (const mode of modes) {
      for (const v of [0n, -(2n ** 100n + 1n), object]) {
        for (const label of mode === "relay" ? all : opened) {
          actual.push(id + " " + observe(relay, mode, v, label));
        }
      }
    }
  }
  compare(actual, modeled, "compiled yield* histories with identities and call traces");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
