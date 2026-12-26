import { createHash } from "node:crypto";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Only these exact test programs are executed. Avoid running arbitrary input
// files or a silently edited fixture via the differential harness.
const fixtures = [
  ["error", "broken", "0c07c0a33ac62ace02c603df6fa25d05be24c243095dac4cfa21a32486dec832"],
  ["fault", "wrong", "ead2948bcf569d9757f7ee5f2a9509f224974bcecc69ae23f520632f22947d00"],
  ["finally", "use", "efb605269dc03433e8e56c18ff82107f65c5abefb305ebc37d0b8df334f5ce2d"],
  ["nested", "nested", "09029b8d734f965798802857a0e17d4c9f9e899d62f0f217544a3e97c0637fb0"],
  ["override", "override", "b9fa1e41efa9c9855b6dfed784d74049c64bae673d0e0a4d082e479dc2301d82"],
  ["restore", "restore", "6c2089f12ea9e8f374508a815825992e98712a90007f6062bf1e9f6adca34fe4"],
  ["specError", "partial", "77c56fcb7afa963897faa0bc01f802895dffcc3aaa7a2393541bb60658c51c1e"],
  ["throw", "choose", "394489db12d85f3c693d65c9ea56518acf21962bd78b22af7efef05f6c235e16"],
  ["unhandled", "bubble", "c1080cf42f703bbe4b0cd7a03a4efdce04cc4f691677019d7b0489a40c276730"],
];
const programs = fixtures.map(([file, name, expected]) => {
  const source = readFileSync(new URL("../blocks/" + file + ".ts", import.meta.url), "utf8");
  if (createHash("sha256").update(source).digest("hex") !== expected) {
    throw Error("Changed control flow fixture " + file);
  }
  return { name, source };
});

const bodies = [
  "return x + 3n;", "throw x;", "return -19n % x;",
  "x += 1n; return 1n / (x - 1n);",
];
const handlers = ["", "catch { throw x; }", "catch { return x; }"];
const cleanups = ["", "x += 4n;", "x /= x;", "return x;", "throw -x;"];
for (const body of bodies) for (const handler of handlers) for (const cleanup of cleanups) {
  programs.push({ name: "f", source:
    "export function f(x: bigint): bigint { try { " + body + " } " + handler +
    " finally { " + cleanup + " } }\n" +
    "function f_ensures(x: bigint, result: bigint): boolean { return result === x + 3n; }\n" +
    "function f_throws(x: bigint, reason: bigint): boolean { return reason === x; }\n",
  });
}

const large = 2n ** 128n + 1n;
const values = [-large, -3n, -2n, -1n, 0n, 1n, 2n, 3n, large];
function observe(fn, post, onThrow, args) {
  let output, result, check;
  try {
    result = fn(...args);
    output = "=" + result;
    check = post;
  } catch (e) {
    if (e instanceof Error) return e.name + " unexpected";
    output = "!" + e;
    result = e;
    check = onThrow;
  }
  if (typeof result !== "bigint") throw Error("Unexpected result " + output);
  try {
    return output + " " + (check ? check(...args, result) : "unexpected");
  } catch (e) {
    if (e instanceof Error) return output + " " + e.name;
    throw e;
  }
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-blocks-"));
try {
  const empty = join(dir, "types");
  mkdirSync(empty);
  const files = programs.map(({source}, i) => {
    const stem = join(dir, "block-" + i);
    writeFileSync(stem + ".ts", source);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", empty, "--outDir", dir, ...files.map(path => path + ".ts")]);
  const modeled = runLean("BlockCases.lean", files);
  const actual = [];
  for (const [i, stem] of files.entries()) {
    const {name, source} = programs[i];
    const post = name + "_ensures", fail = name + "_throws";
    const names = source.includes("function " + fail + "(") ? [post, fail] : [post];
    const js = readFileSync(stem + ".js", "utf8");
    writeFileSync(stem + ".mjs", js + "\nexport { " + names.join(", ") + " };\n");
    const m = await import(pathToFileURL(stem + ".mjs"));
    const inputs = m[name].length === 1 ? values.map(x => [x]) : values.flatMap(x => values.map(y => [x, y]));
    for (const args of inputs) {
      actual.push(i + " [" + args.join(",") + "] " + observe(m[name], m[post], m[fail], args));
    }
  }
  compare(actual, modeled, "compiled control flow completions and selected assertions");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
