import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Only the fixed chains below are compiled and executed. Lean reads
// both the source and the original emitted text, before instrumentation.
const cases = [
  ["Promise.resolve(x).then(y => y + 1n)", "result === x + 1n"],
  ["Promise.resolve(x).then(y => y - 1n)", "result === x + 1n"],
  ["Promise.reject(x).then(undefined, e => e + 1n)", "result === x + 1n"],
  ["Promise.resolve(x).then().then(() => x + 1n)", "result === x + 1n"],
  ["Promise.resolve(x + 1n).then(x => x)", "result === x + 1n"],
  ["Promise.resolve<bigint>(x).then((y: bigint) => { const z: bigint = y * x; return z; })",
    "result === x * x"],
  ["Promise.resolve(x).then(y => { throw y; }, e => e).then(z => z + 1n)", "result === x"],
  ["Promise.resolve(x).then(y => { if (y < 0n) { throw -y; } return y; })" +
    ".catch((err: bigint) => err).then(z => z + 1n)",
    "x < 0n ? result === 1n - x : result === x + 1n"],
  ["Promise.resolve(x).finally(() => x * x).then(y => y + 1n)", "result === x + 1n"],
  ["Promise.reject<bigint>(x).finally(() => 9n).catch((e: bigint) => e + 1n)", "result === x + 1n"],
  ["Promise.resolve(x).finally(() => { throw x + 1n; }).catch((e: bigint) => e)", "result === x + 1n"],
  ["Promise.resolve(x).finally(() => { throw x; })", "result === x"],
  ["Promise.resolve(x + 1n).finally(() => {}).finally(() => x)", "result === x + 1n"],
  ["Promise.reject<bigint>(x).finally(() => { throw x + 1n; })", "result === x"],
  ["Promise.resolve(x).finally(() => { if (x < 0n) { throw -x; } return x; }).catch((e: bigint) => e)",
    "x < 0n ? result === -x : result === x"],
];
const inputs = [-(2n ** 128n + 1n), -5n, 0n, 1n, 17n, 2n ** 128n + 1n];

function compile(temp) {
  const typeRoots = join(temp, "empty");
  mkdirSync(typeRoots);
  const paths = cases.map(([body, post], index) => {
    const path = join(temp, "chain-" + index);
    writeFileSync(path + ".ts", "export function use(x: bigint): Promise<bigint> { return " +
      body + "; }\nfunction use_ensures(x: bigint, result: bigint): boolean { return " + post + "; }\n");
    return path;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", temp, ...paths.map(p => p + ".ts")]);
  return paths;
}

async function runNode(files) {
  const rows = [];
  for (const [i, path] of files.entries()) {
    // Expose the private predicate only in this copy for direct observation.
    const source = readFileSync(path + ".js", "utf8");
    writeFileSync(path + ".mjs", source + "\nexport { use_ensures };\n");
    const { use, use_ensures } = await import(pathToFileURL(path + ".mjs"));
    for (const x of inputs) {
      // Count FIFO checkpoints before the final reaction runs. Each
      // checkpoint queues its successor at the back of the queue.
      let active = true;
      let ticks = 0;
      function observe(status, value) {
        active = false;
        return [status, value];
      }
      const result = use(x).then(v => observe("fulfilled", v), e => observe("rejected", e));
      queueMicrotask(function tick() {
        if (!active) return;
        if (++ticks > 100) throw Error("Unexpectedly long chain");
        queueMicrotask(tick);
      });
      const [status, value] = await result;
      if (typeof value !== "bigint") throw Error("Expected a bigint result");
      const accepted = status === "fulfilled" && use_ensures(x, value);
      rows.push([i, x, status, value, accepted, ticks].join(" "));
    }
  }
  return rows;
}

const temp = mkdtempSync(join(tmpdir(), "ts-verify-promise-"));
try {
  const files = compile(temp);
  const modeled = runLean("PromiseSourceCases.lean", files);
  compare(await runNode(files), modeled, "promise-chain outcomes, assertions and FIFO checkpoints from tsc-rs");
} finally {
  rmSync(temp, { recursive: true, force: true });
}
