import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Only this fixed corpus is compiled and executed.
const programs = [
  ["gap", `export async function gap(x: bigint, y: bigint): Promise<bigint> {
    const d = await (x - y);
    if (d < 0n) {
        throw await (-d);
    }
    return await d;
}
function gap_ensures(x: bigint, y: bigint, result: bigint): boolean {
    return x >= y && result === x - y;
}
function gap_rejects(x: bigint, y: bigint, reason: bigint): boolean {
    return x < y && reason === y - x;
}`, "gap"],
  ["gap", `export async function gap(x: bigint, y: bigint): Promise<bigint> {
    const d = await (x - y);
    if (d < 0n) {
        throw await d;
    }
    return await d;
}
function gap_ensures(x: bigint, y: bigint, result: bigint): boolean {
    return x >= y && result === x - y;
}
function gap_rejects(x: bigint, y: bigint, reason: bigint): boolean {
    return x < y && reason === y - x;
}`, "gapBroken"],
  ["combine", `export async function combine(x: bigint, y: bigint, extra: bigint): Promise<bigint> {
    try {
        const d = await (x - y);
        if (d < 0n) {
            throw await d;
        }
        return d + extra;
    } catch {
        return await (y - x + extra);
    } finally {
        await 0n;
    }
}
function combine_ensures(x: bigint, y: bigint, extra: bigint, result: bigint): boolean {
    return x < y ? result === y - x + extra : result === x - y + extra;
}`, "combine"],
  ["invoke", `export async function invoke(): Promise<bigint> {
    return await 9n;
}
function invoke_ensures(result: bigint): boolean {
    return result === 9n;
}`],
  ["sum", `export async function sum(a: bigint, b: bigint, c: bigint, d: bigint): Promise<bigint> {
    const x = await (a+b);
    const y = await (c+d);
    return x+y;
}
function sum_ensures(i: bigint, j: bigint, k: bigint, l: bigint, v: bigint): boolean {
    return v === l + k + j + i;
}`],
  ["relay", `export async function relay(x: bigint, y: bigint): Promise<bigint> {
    try {
        throw await (x + y);
    } catch (e) {
        throw await e;
    }
}
function relay_ensures(x: bigint, y: bigint, result: bigint): boolean {
    return false;
}
function relay_rejects(a: bigint, b: bigint, reason: bigint): boolean {
    return reason === a + b;
}`],
];

function add(body, post, reject) {
  const rejection = reject === undefined ? "" : `
function use_rejects(a: bigint, b: bigint, reason: bigint): boolean {
    return ${reject};
}`;
  programs.push(["use", `export async function use(x: bigint, y: bigint): Promise<bigint> {
    ${body}
}
function use_ensures(a: bigint, b: bigint, result: bigint): boolean {
    return ${post};
}${rejection}`]);
}
add("try {throw await x;} catch {return await y;} finally {await 0n;}", "result === b");
add("try {return await x;} finally {throw await y;}", "false", "reason === b");
add("try {throw await x;} finally {return await y;}", "result === b", "false");
add("try {if(x<y){throw await x;} return y;} catch {return await y;} finally {await 0n;}", "result === b");
add("if(x<y){throw x;} return y;", "result === b");
add("if(x>y){return x;} throw y;", "result === a", "reason === b");
add("if(x>y){return x;} throw y;", "result === b", "reason === a");
add("throw await (x*y);", "true", "reason === a*b");
add("const a=await x+1n;const b=await y-1n;return await (a*b);", "result === (a+1n)*(b-1n)");
add("try {try {throw await x;} finally {await y;}} catch (reason) {throw reason;}",
  "false", "reason === a");
add("try {return x;} catch {await y; throw await y;}", "result === a");
add("try {throw x;} catch {throw y;} finally {return await (x-y);}", "result === a-b");
add("if(x<0n){return await (-x);} return await y;", "a<0n ? result === -a : result === b");
add("const d=await (x+y); if(d===0n){throw d;} return await d;", "result === a+b", "reason === 0n");

function compile(dir) {
  const files = programs.map(([, source, fixture], i) => {
    const text = source + "\n";
    if (fixture && readFileSync(new URL("../async/" + fixture + ".ts", import.meta.url), "utf8") !== text) {
      throw Error("Unexpected async contract fixture " + fixture);
    }
    const stem = join(dir, "contract-" + i);
    writeFileSync(stem + ".ts", text);
    return stem;
  });
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...files.map(path => path + ".ts")]);
  return files;
}

const large = 2n ** 128n + 1n;
const samples = [-large, -2n, 0n, 5n, large];
function tuples(n) {
  if (n === 0) return [[]];
  const rest = tuples(n - 1);
  return samples.flatMap(x => rest.map(xs => [x, ...xs]));
}

function observe(fn, post, onReject, args) {
  return new Promise((resolve, reject) => {
    let tick = 0, done = false;
    function finish(tag, value, assert) {
      if (typeof value !== "bigint") throw Error("Expected bigint result or reason");
      done = true;
      resolve(tick + " " + tag + value + " " + (assert ? assert(...args, value) : false));
    }
    fn(...args).then(v => finish("=", v, post), e => finish("!", e, onReject)).catch(reject);
    function marker() {
      if (done) return;
      if (++tick > 32) return reject(Error("Pending promise in fixed async fixture"));
      queueMicrotask(marker);
    }
    queueMicrotask(marker);
  });
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-async-contract-"));
try {
  const files = compile(dir);
  const modeled = runLean("AsyncContractCases.lean", files);
  const actual = [];
  for (const [i, stem] of files.entries()) {
    const [name, source] = programs[i];
    const post = name + "_ensures", fail = name + "_rejects";
    const expose = source.includes("function " + fail + "(") ? [post, fail] : [post];
    const js = readFileSync(stem + ".js", "utf8");
    writeFileSync(stem + ".mjs", js + "\nexport { " + expose.join(", ") + " };\n");
    const module = await import(pathToFileURL(stem + ".mjs"));
    const fn = module[name];
    for (const args of tuples(fn.length)) {
      const result = await observe(fn, module[post], module[fail], args);
      actual.push(i + " [" + args.join(",") + "] " + result);
    }
  }
  compare(actual, modeled, "compiled async settlements, job counts and selected assertions");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
