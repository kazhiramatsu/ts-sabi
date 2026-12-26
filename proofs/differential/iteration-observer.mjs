import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { promiseHooks } from "node:v8";
import { compiler, run } from "./runner.mjs";

export function compile(dir, programs) {
  const files = programs.map(([text, fixture], i) => {
    const source = text + "\n";
    if (fixture && readFileSync(new URL("../async/" + fixture + ".ts", import.meta.url), "utf8") !== source) {
      throw Error("Unexpected iteration fixture " + fixture);
    }
    const stem = join(dir, "iteration-" + i);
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

// Only instrument a second copy of the fixed test input. Its methods
// also check the receiver and argument count for each actual call.
export function instrument(js) {
  const begin = name => "if (this !== " + (name === "acquire" ? "source" : "__iterator")
    + " || arguments.length) throw Error('Wrong receiver or arity'); __trace.push('" + name + "');";
  return `export const __trace = [];
let __iterator;
` + js.replace("[Symbol.asyncIterator]() {", "[Symbol.asyncIterator]() { " + begin("acquire"))
    .replace(/return \{(\s+)next\(\) \{/, "return __iterator = {$1next() { " + begin("next"))
    .replace("return() {", "return() { " + begin("return"))
    .replace(/^(\s+)log = ([^;\n]+);/gm, '$1log = $2; __trace.push("log(" + log + ")");');
}

// A marker runs immediately before each resume and immediately after
// settlement. Observe the actual returned promise, including whether it
// is still pending when the close method has already performed its write.
export async function observe(use, check, reject, x, log) {
  const settled = new Set();
  const stop = promiseHooks.createHook({ settled(p) { settled.add(p); } });
  let target;
  let done = false;
  const states = [];
  function marker() {
    if (done || states.length >= 10) return;
    states.push((settled.has(target) ? "S:" : "P:") + (log ? log.join("/") : ""));
    queueMicrotask(marker);
  }
  queueMicrotask(marker);
  let value;
  let failed = false;
  try {
    target = use(x);
    value = await target;
  } catch (reason) {
    value = reason;
    failed = true;
  } finally {
    done = true;
    stop();
  }
  if (typeof value !== "bigint") throw Error("Expected a bigint completion, got " + value);
  if (states.length >= 10 || !states.at(-1)?.startsWith("S:")) throw Error("Missed settlement");
  const result = (failed ? "throw(" : "ok(") + value + ")";
  const fields = [result, failed === reject && check(x, value), states.length - 1];
  return log ? [...fields, states.join("|")] : fields;
}

export function traceSuppressed(js) {
  const errors = `
            for (const key of ["error", "suppressed"]) {
                const d = Object.getOwnPropertyDescriptor(e, key);
                if (!d || !d.configurable || !d.writable || d.enumerable || typeof d.value !== "bigint") {
                    throw Error("Bad SuppressedError descriptor");
                }
            }
            __errors.push(newest, older);`;
  return "export const __errors = [];\n" + js
    .replace("const older = e.suppressed;", line => line + errors);
}

const large = 2n ** 128n + 1n;
export const inputs = [-large, -5n, -2n, 0n, 1n, 3n, 5n, large];
