import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, runLean } from "./runner.mjs";
import { compile, inputs, observe, traceSuppressed } from "./iteration-observer.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Closed fixture matrix. The two possible callback failures are
// independent, and all three registration modes must follow LIFO order.
const base = `export async function use(x: bigint): Promise<bigint> {
    let log = 0n;
    const stack = new AsyncDisposableStack();
    stack.use({
        async [Symbol.asyncDispose]() {
            log = log * 10n + 1n;
            throw x + 1n;
        }
    });
    stack.adopt(x + 2n, async (value) => {
        log = log * 10n + 2n;
        throw value;
    });
    const moved = stack.move();
    if (!stack.disposed || moved.disposed) {
        throw 0n;
    }
    moved.defer(async () => {
        if (!moved.disposed) {
            throw 0n;
        }
        await moved.disposeAsync();
        log = log * 10n + 3n;
    });
    try {
        await moved.disposeAsync();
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
    await moved.disposeAsync();
    return log;
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === 11n * x + 333n;
}`;
function variant(kind, useFault, adoptFault) {
  let text = base;
  if (kind !== "async") text = text.replace("async [Symbol.asyncDispose]", "[Symbol.dispose]");
  if (kind === "sync") text = text.replace("new AsyncDisposableStack", "new DisposableStack")
    .replace(", async (value)", ", (value)").replace("defer(async (", "defer((")
    .replaceAll("await moved.disposeAsync();", "moved.dispose();");
  if (!useFault) text = text.replace("            throw x + 1n;\n", "");
  if (!adoptFault) text = text.replace("        throw value;\n", "");
  if (!useFault && !adoptFault) text = text.replace("10n + 2n;", "10n + value;");
  const post = useFault && adoptFault ? "11n * x + 333n"
    : useFault ? "x + 322n"
    : adoptFault ? "x + 323n"
    : "10n * x + 321n";
  return text.replace("11n * x + 333n", post);
}

const programs = [];
for (const kind of ["async", "fallback", "sync"]) {
  for (const useFault of [false, true]) {
    for (const adoptFault of [false, true]) {
      const code = variant(kind, useFault, adoptFault);
      let fixture;
      if (kind === "async" && useFault && adoptFault) fixture = "stack";
      if (kind === "sync" && !useFault && !adoptFault) fixture = "stackSync";
      if (kind === "fallback" && !useFault && !adoptFault) fixture = "stackFallback";
      programs.push([code, fixture]);
      if (useFault || adoptFault) {
        const throwing = code.replace("return log + ", "throw log + ")
          .replace("return log + e;", "throw log + e;").replace("use_ensures", "use_rejects");
        programs.push([throwing]);
      }
    }
  }
}
programs.push([base.replace("return log + newest", "throw log + newest")
  .replace("use_ensures", "use_rejects"), "stackReject"]);
programs.push([base.replace("333n", "342n"), "stackBroken"]);
programs.push([variant("sync", true, true).replace("return log + newest", "throw log + newest"),
  "stackStatusBroken"]);

// On the traced copy use ordinary functions to expose receiver and
// arguments. The original arrows never inspect either value.
function stackTrace(js) {
  return traceSuppressed(`export const __trace = [];
let __resource;
` + js.replace("stack.use({", "stack.use(__resource = {")
    .replace(/\[Symbol\.(?:asyncDispose|dispose)\]\(\) \{/, body =>
      body + " if (this !== __resource || arguments.length) throw Error('use'); __trace.push('use');")
    .replace("(value) => {", "function (value) { if (this !== undefined || arguments.length !== 1) throw Error('adopt'); __trace.push('adopt(' + value + ')');")
    .replace("() => {", "function () { if (this !== undefined || arguments.length) throw Error('defer'); __trace.push('defer');")
    .replace(/^(\s+)((?:await )?moved\.dispose(?:Async)?\(\);)/gm, "$1__trace.push('dispose'); $2")
    .replace(/^(\s+)log = ([^;\n]+);/gm, '$1log = $2; __trace.push("log(" + log + ")");'));
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-disposable-stacks-"));
try {
  const files = compile(dir, programs);
  const modeled = runLean("DisposableStackCases.lean", files);
  const actual = [];
  for (const [i, stem] of files.entries()) {
    const js = readFileSync(stem + ".js", "utf8");
    const rejecting = js.includes("function use_rejects(");
    const name = rejecting ? "use_rejects" : "use_ensures";
    writeFileSync(stem + ".mjs", js + "\nexport { " + name + " as check };\n");
    writeFileSync(stem + "-trace.mjs", stackTrace(js));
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
  compare(actual, modeled, "disposable stack moves, reentrancy, callbacks, suppression and promise checkpoints");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
