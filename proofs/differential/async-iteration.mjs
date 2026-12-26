import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, runLean } from "./runner.mjs";
import { compile, inputs, instrument, observe } from "./iteration-observer.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Compile only the fixed text below. Checked-in files are read as
// drift checks and never loaded as executable input.

const throwing = `export async function use(x: bigint): Promise<bigint> {
    let log = 0n;
    const item = Promise.resolve({ done: false as const, value: x + 1n });
    const closing = Promise.reject(x + 5n);
    const source: AsyncIterable<bigint> = {
        [Symbol.asyncIterator]() {
            log = log * 10n + 1n;
            return {
                next() {
                    log = log * 10n + 2n;
                    return item;
                },
                return() {
                    log = log * 10n + 4n;
                    return closing;
                }
            };
        }
    };
    try {
        for await (const y of source) {
            log = log * 10n + 3n;
            throw y;
        }
    } catch (e) {
        if (typeof e === "bigint") {
            throw e + log;
        }
        throw e;
    }
    return log;
}
function use_rejects(x: bigint, reason: bigint): boolean {
    return reason === x + 1235n;
}`;
const normal = throwing.replace("Promise.reject(x + 5n)", "Promise.resolve({ done: true as const, value: 0n })");
const expectReturn = body => body.replace("use_rejects(x: bigint, reason: bigint)", "use_ensures(x: bigint, result: bigint)")
  .replace("return reason", "return result");
const earlyBreak = expectReturn(normal).replace("throw y;", "break;")
  .replace("return log;", "return log + x;").replace("x + 1235n", "x + 1234n");
const earlyReturn = throwing.replace("throw y;", "return y + log;").replace("1235n", "1239n");
const rejectedPull = expectReturn(normal)
  .replace("Promise.resolve({ done: false as const, value: x + 1n })", "Promise.reject(x + 1n)")
  .replace("throw e + log;", "return e + log;").replace("1235n", "13n");
const branch = text => text.replace("throw y;", "if (y < 0n) { throw y; } return y + log;");
const recover = text => expectReturn(text).replace("throw e + log;", "return e + log;");

const programs = [
  [earlyBreak, "iteration"],
  [throwing, "iterationReject"],
  [earlyReturn, "iterationClose"],
  [rejectedPull, "iterationPull"],
  [throwing.replace("1235n", "1239n"), "iterationBroken"],
  [throwing.replace("use_rejects", "use_ensures"), "iterationStatusBroken"],
  [normal],
  [recover(normal)],
  [recover(throwing)],
  [earlyBreak.replace("done: false", "done: true").replace("1234n", "12n")],
  [earlyBreak.replace("break;", "return y + log;").replace("1234n", "124n")],
  [earlyBreak.replace("10n + 3n", "10n + y").replace("x + 1234n", "11n * x + 1214n")],
  [branch(throwing)],
  [branch(recover(normal))],
  [earlyReturn.replace("return y + log;", "break;")],
  [rejectedPull.replace("return e + log;", "throw e + log;").replace("use_ensures", "use_rejects")],
];

const dir = mkdtempSync(join(tmpdir(), "ts-verify-iterations-"));
try {
  const files = compile(dir, programs);
  const modeled = runLean("AsyncIterationCases.lean", files);
  const actual = [];
  for (const [i, stem] of files.entries()) {
    const js = readFileSync(stem + ".js", "utf8");
    const rejecting = js.includes("function use_rejects(");
    const name = rejecting ? "use_rejects" : "use_ensures";
    writeFileSync(stem + ".mjs", js + "\nexport { " + name + " as check };\n");
    writeFileSync(stem + "-trace.mjs", instrument(js));
    const { use, check } = await import(pathToFileURL(stem + ".mjs"));
    const { use: traced, __trace } = await import(pathToFileURL(stem + "-trace.mjs"));
    for (const x of inputs) {
      __trace.length = 0;
      const original = await observe(use, check, rejecting, x);
      const measured = await observe(traced, check, rejecting, x, __trace);
      if (original.join("/") !== measured.slice(0, 3).join("/")) throw Error("Instrumented result differs");
      actual.push([i, x, ...measured].join(" "));
    }
  }
  compare(actual, modeled, "async iterator completions, pending checkpoints, receivers, writes and contracts");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
