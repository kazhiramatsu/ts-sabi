import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// All executable inputs are fixed here. Only the private copies used in
// Node additionally expose the predicate for direct observation.
const sign = "x < 0n ? result === -x : result === x";
function fixture(wait) {
  const body = `    try {
        return ${wait ? "await " : ""}Promise.resolve(x)
            .then(y => {
                if (y < 0n) { throw -y; }
                return y;
            })
            .finally(() => {});
    } catch {
        return -x;
    } finally {}`;
  return [body, sign, wait ? "returnAwait" : "returnBare"];
}
const id = "result === x", inc = "result === x + 1n", neg = "result === -x";
const cases = [
  fixture(true), fixture(false),
  ["return await Promise.resolve(x);", id],
  ["return Promise.resolve(x);", id],
  ["try { return await Promise.reject(x); } catch { return -x; }", neg],
  ["try { return Promise.reject(x); } catch { return -x; }", neg],
  ["return await Promise.reject<bigint>(x);", id],
  ["return await Promise.resolve(x).then(y => y + 1n);", inc],
  ["return Promise.resolve(x).then(y => y + 1n);", inc],
  ["return Promise.reject<bigint>(x).catch((e: bigint) => -e);", neg],
  ["return Promise.resolve(x).then().then(y => y + 1n).then(y => y * x);", "result === (x + 1n) * x"],
  ["return Promise.reject(x).then(undefined, e => e + 1n).finally(() => {});", inc],
  ["try { return await Promise.resolve(x).then(y => { throw y; }); } catch { throw -x; }", id],
  ["try { return await Promise.reject(x); } catch { throw x; } finally { return x + 1n; }", inc],
  ["try { return await Promise.resolve(x); } finally { throw -x; }", id],
  ["try { return await Promise.resolve(x); } finally { return -x; }", neg],
  ["return await Promise.reject<bigint>(x).finally(() => x).catch((e: bigint) => -e);", neg],
  ["return await Promise.resolve(x).finally(() => {}).finally(() => x).then(y => y + 1n);", inc],
  ["try { return await Promise.resolve(x).finally(() => { throw x; }); } catch { return -x; }", neg],
  ["return await Promise.resolve(x).finally(() => { if (x < 0n) { throw -x; } return x; })" +
    ".catch((e: bigint) => e);", sign],
  ["return await Promise.resolve(x).then(y => { if (y < 0n) { throw -y; } return y; })" +
    ".catch((err: bigint) => err).finally(() => 0n);", sign],
  ["return Promise.resolve(x).then(y => -y).finally(() => { throw x + 1n; })" +
    ".catch((e: bigint) => e);", inc],
  ["try { return await Promise.reject(x).then().catch(() => { throw x; }); }" +
    " catch { const a: bigint = x + 1n; return a; } finally {}", inc],
  ["return await Promise.resolve(x).then(y => y - 1n);", inc],
];
const inputs = [-(2n ** 128n + 1n), -5n, -1n, 0n, 1n, 17n, 2n ** 128n + 1n];

function compile(dir) {
  const paths = cases.map(([body, post, fixture], i) => {
    const ts = "export async function use(x: bigint): Promise<bigint> {\n" + body +
      "\n}\nfunction use_ensures(x: bigint, result: bigint): boolean {\n    return " + post + ";\n}\n";
    if (fixture && readFileSync(new URL("../async/" + fixture + ".ts", import.meta.url), "utf8") !== ts) {
      throw Error("Unexpected async fixture " + fixture);
    }
    const path = join(dir, "async-" + i);
    writeFileSync(path + ".ts", ts);
    return path;
  });
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...paths.map(path => path + ".ts")]);
  return paths;
}

async function observe(use, post, x) {
  let active = true, ticks = 0;
  function done(status, value) {
    active = false;
    return [status, value];
  }
  const result = use(x).then(v => done("fulfilled", v), e => done("rejected", e));
  queueMicrotask(function tick() {
    if (!active) return;
    if (++ticks > 100) throw Error("The fixed chain did not settle");
    queueMicrotask(tick);
  });
  const [status, value] = await result;
  if (typeof value !== "bigint") throw Error("Expected bigint");
  return [status, value, status === "fulfilled" && post(x, value), ticks].join(" ");
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-async-chains-"));
try {
  const files = compile(dir);
  const modeled = runLean("AsyncChainCases.lean", files);
  const actual = [];
  for (const [i, stem] of files.entries()) {
    const source = readFileSync(stem + ".js", "utf8");
    writeFileSync(stem + ".mjs", source + "\nexport { use_ensures };\n");
    const { use, use_ensures } = await import(pathToFileURL(stem + ".mjs"));
    for (const x of inputs) actual.push(i + " " + x + " " + await observe(use, use_ensures, x));
  }
  compare(actual, modeled, "compiled async chain outcomes, assertions and FIFO checkpoints");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
