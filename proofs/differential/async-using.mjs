import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, runLean } from "./runner.mjs";
import { compile, inputs, instrument, observe, traceSuppressed } from "./iteration-observer.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Exhaust the supported control shapes, including triple failure.
// Only these fixed texts are compiled. Fixture files are drift checks.
const base = `export async function use(x: bigint): Promise<bigint> {
    let log = 0n;
    const resource = {
        async [Symbol.asyncDispose]() {
            log = log * 10n + 4n;
            throw x + 11n;
        }
    };
    const item = Promise.resolve({ done: false as const, value: resource });
    const closing = Promise.reject(x + 13n);
    const source: AsyncIterable<AsyncDisposable> = {
        [Symbol.asyncIterator]() {
            log = log * 10n + 1n;
            return {
                next() {
                    log = log * 10n + 2n;
                    return item;
                },
                return() {
                    log = log * 10n + 5n;
                    return closing;
                }
            };
        }
    };
    try {
        for await (await using r of source) {
            log = log * 10n + 3n;
            throw x + 7n;
        }
    } catch (e) {
        if (e instanceof SuppressedError) {
            const newest: bigint = e.error;
            const older: bigint = e.suppressed;
            return log + newest * 10n + older;
        }
        if (typeof e === "bigint") {
            return log + e;
        }
        throw e;
    }
    return log;
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === 11n * x + 12462n;
}`;

function source(kind, fault, reject, body) {
  let text = base;
  if (kind !== "async") text = text.replace("async [Symbol.asyncDispose]", "[Symbol.dispose]")
    .replace("AsyncIterable<AsyncDisposable>", "AsyncIterable<Disposable>");
  if (kind === "sync") text = text.replace("await using r", "using r");
  if (!fault) text = text.replace("            throw x + 11n;\n", "");
  if (!reject) text = text.replace("Promise.reject(x + 13n)", "Promise.resolve({ done: true as const, value: 0n })");
  if (body === "break") text = text.replace("throw x + 7n;", "break;");
  if (body === "return") text = text.replace("throw x + 7n;", "return x + log;");
  const expected = fault && body === "throw" ? "11n * x + 12462n"
    : fault ? "x + 12356n"
    : body === "throw" ? "x + 12352n"
    : reject ? "x + 12358n"
    : body === "return" ? "x + 123n"
    : "12345n";
  return text.replace("11n * x + 12462n", expected);
}

const programs = [];
for (const kind of ["async", "fallback", "sync"]) {
  for (const fault of [false, true]) {
    for (const reject of [false, true]) {
      for (const body of ["break", "return", "throw"]) {
        let fixture;
        if (kind === "async" && fault && reject && body === "throw") fixture = "usingIteration";
        if (kind === "sync" && !fault && reject && body === "break") fixture = "usingIterationSync";
        programs.push([source(kind, fault, reject, body), fixture]);
      }
    }
  }
}
const rethrow = source("fallback", true, true, "return")
  .replace("return log + e;", "throw log + e;").replace("use_ensures", "use_rejects");
programs.push([rethrow, "usingIterationFallback"]);
programs.push([base.replace("12462n", "12426n"), "usingIterationBroken"]);
programs.push([rethrow.replace("use_rejects", "use_ensures"), "usingIterationStatusBroken"]);
programs.push([base.replace("return log + newest", "throw log + newest").replace("use_ensures", "use_rejects")]);

function resourceTrace(js) {
  const disposal = "if (this !== resource || arguments.length) throw Error('Bad dispose call'); __trace.push('dispose');";
  return traceSuppressed(instrument(js))
    .replace(/\[Symbol\.(?:asyncDispose|dispose)\]\(\) \{/, method => method + disposal);
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-using-iterations-"));
try {
  const files = compile(dir, programs);
  const modeled = runLean("AsyncUsingCases.lean", files);
  const actual = [];
  for (const [i, stem] of files.entries()) {
    const js = readFileSync(stem + ".js", "utf8");
    const rejecting = js.includes("function use_rejects(");
    const name = rejecting ? "use_rejects" : "use_ensures";
    writeFileSync(stem + ".mjs", js + "\nexport { " + name + " as check };\n");
    writeFileSync(stem + "-trace.mjs", resourceTrace(js));
    const { use, check } = await import(pathToFileURL(stem + ".mjs"));
    const { use: traced, __trace, __errors } = await import(pathToFileURL(stem + "-trace.mjs"));
    for (const x of inputs) {
      __trace.length = __errors.length = 0;
      const original = await observe(use, check, rejecting, x);
      const measured = await observe(traced, check, rejecting, x, __trace);
      if (original.join("/") !== measured.slice(0, 3).join("/")) throw Error("Instrumented result differs");
      actual.push([i, x, ...measured, __errors.length ? __errors.join('/') : '-'].join(" "));
    }
  }
  compare(actual, modeled, "using and await using loops, close order, disposal ticks, suppressed error fields and contracts");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
