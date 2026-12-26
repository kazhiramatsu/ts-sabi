import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Compile only the fixed text below. Checked-in files are read as
// drift checks and never loaded as executable input.
const proxy = `export function use(x: bigint): Promise<bigint> {
    let log = 0n;
    const result = new Promise<unknown>((resolve, reject) => {
        class Box {
            get then() {
                log = log * 10n + 1n;
                reject(x - 1n);
                resolve(x - 2n);
                return function (this: Box, ok: (n: bigint) => void, fail: (n: bigint) => void) {
                    log = log * 10n + 2n;
                    ok(x + log);
                    fail(x);
                    throw x;
                };
            }
        }
        const value: Box = new Proxy(new Box(), {
            get(obj, key, self) {
                log = log * 10n + 3n;
                reject(x);
                return Reflect.get(obj, key, self);
            }
        });
        resolve(value);
        log = log * 10n + 4n;
        reject(x);
    });
    return result.then(v => typeof v === "bigint" ? v : 0n);
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === x + 3142n;
}`;
const reject = proxy.replace("ok(x + log);\n                    fail(x);",
  "fail(x + log);\n                    ok(x);");
const getter = proxy.replace(/return function \(this: Box,[\s\S]*?\n                \};/, "throw x + log;")
  .replace("3142n", "31n");
const expectsFailure = text => text.replace("use_ensures", "use_rejects");
const direct = text => text.replace(/new Proxy\(new Box\(\), \{[\s\S]*?\n        \}\);/, "new Box();")
  .replace("3142n", "142n").replace("31n;", "1n;");

const programs = [
  [proxy, "thenable"],
  [proxy.replace("3142n", "3124n"), "thenableBroken"],
  [expectsFailure(getter), "thenableGetter"],
  [expectsFailure(reject), "thenableReject"],
  [reject, "thenableStatusBroken"],
  [direct(proxy)],
  [direct(expectsFailure(getter))],
  [direct(expectsFailure(reject))],
  [direct(reject)],
  [getter],
  [expectsFailure(proxy)],
  [proxy.replace("10n + 3n", "10n + x").replace("x + 3142n", "1001n * x + 142n")],
  [proxy.replace("10n + 1n", "10n - x").replace("x + 3142n", "3042n - 99n * x")],
  [proxy.replace("10n + 4n", "10n + x").replace("x + 3142n", "3102n + 11n * x")],
  [proxy.replace("ok(x + log)", "ok(x * x + log)").replace("x + 3142n", "x * x + 3142n")],
  [expectsFailure(getter).replace("throw x + log", "throw -log").replace("x + 31n", "-31n")],
];

function compile(dir) {
  const files = programs.map(([text, fixture], i) => {
    const source = text + "\n";
    if (fixture && readFileSync(new URL("../async/" + fixture + ".ts", import.meta.url), "utf8") !== source) {
      throw Error("Unexpected thenable fixture " + fixture);
    }
    const stem = join(dir, "thenable-" + i);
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

const executor = `new Promise((outerOk, outerFail) => {
        let reading = false;
        const resolve = v => {
            if (v === value) {
                __trace.push("Get");
                reading = true;
                try { return outerOk(v); } finally { reading = false; }
            }
            if (!reading) throw Error("Late reentry");
            __trace.push("resolve(" + v + ")");
            return outerOk(v);
        };
        const reject = reason => {
            if (reading) __trace.push("reject(" + reason + ")");
            return outerFail(reason);
        };`;
const callback = `return function (innerOk, innerFail) {
                    if (this !== value || innerOk === outerOk || innerFail === outerFail) throw Error("Then receiver or resolving pair");
                    __trace.push("Then");
                    let settled = false;
                    const ok = n => {
                        if (!settled) __trace.push("first-ok(" + n + ")");
                        settled = true;
                        return innerOk(n);
                    };
                    const fail = n => {
                        if (!settled) __trace.push("first-throw(" + n + ")");
                        settled = true;
                        return innerFail(n);
                    };`;

function instrument(js) {
  const copy = js
    .replace(/^(\s+)log = ([^;\n]+);/gm, '$1log = $2; __trace.push("log(" + log + ")");')
    .replace("new Promise((resolve, reject) => {", executor)
    .replace("get then() {", 'get then() { if (this !== value) throw Error("Getter receiver"); __trace.push("Getter");')
    .replace("get(obj, key, self) {", 'get(obj, key, self) { if (self !== value || key !== "then" || !(obj instanceof Box)) throw Error("Trap"); __trace.push("Trap");')
    .replace("return function (ok, fail) {", callback)
    .replace('v => typeof v === "bigint" ? v : 0n', 'v => { __trace.push("handler-ok(" + v + ")"); return typeof v === "bigint" ? v : 0n; }');
  if (js.includes("return function")) return copy;
  return copy.replace(/throw (-?[xlog][^;\n]*);/, 'throw __raised($1);');
}

const helper = `export const __trace = [];
function __raised(n) {
    __trace.push("first-throw(" + n + ")");
    return n;
}
`;

async function observe(use, check, reject, x) {
  let done = false;
  let ticks = 0;
  function marker() {
    if (!done && ++ticks < 64) queueMicrotask(marker);
  }
  queueMicrotask(marker);
  let value;
  let failed = false;
  try {
    value = await use(x);
  } catch (reason) {
    value = reason;
    failed = true;
  } finally {
    done = true;
  }
  if (typeof value !== "bigint") throw Error("Expected a bigint completion, got " + value);
  if (ticks < 1 || ticks >= 64) throw Error("Unmeasured turns");
  const result = (failed ? "throw(" : "ok(") + value + ")";
  return [result, failed === reject && check(x, value), ticks - 1];
}

const large = 2n ** 128n + 1n;
const inputs = [-large, -5n, -2n, 0n, 1n, 3n, 5n, large];
const dir = mkdtempSync(join(tmpdir(), "ts-verify-thenables-"));
try {
  const files = compile(dir);
  const modeled = runLean("ThenableCases.lean", files);
  const actual = [];
  for (const [i, stem] of files.entries()) {
    const js = readFileSync(stem + ".js", "utf8");
    const rejecting = js.includes("function use_rejects(");
    const name = rejecting ? "use_rejects" : "use_ensures";
    writeFileSync(stem + ".mjs", js + "\nexport { " + name + " as check };\n");
    writeFileSync(stem + "-trace.mjs", helper + instrument(js));
    const { use, check } = await import(pathToFileURL(stem + ".mjs"));
    const { use: traced, __trace } = await import(pathToFileURL(stem + "-trace.mjs"));
    for (const x of inputs) {
      __trace.length = 0;
      const original = await observe(use, check, rejecting, x);
      const measured = await observe(traced, check, rejecting, x);
      if (original.join("/") !== measured.join("/")) throw Error("Instrumented result differs");
      __trace.push("last-" + measured[0]);
      actual.push([i, x, ...original, __trace.join("/")].join(" "));
    }
  }
  compare(actual, modeled, "class thenables, proxy receivers, reentrant calls, settlement and FIFO jobs");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
