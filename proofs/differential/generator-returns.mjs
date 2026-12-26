import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Inputs to the compiler and runtime are limited to these fixed cases.
const programs = [];
for (const async of [false, true]) {
  const name = async ? "asyncReturns" : "returns";
  const wait = async ? "await " : "";
  const first = "const y = yield " + wait + "x;\n    ";
  const same = "result === sent";
  const add = (body, claim = same, fixture) => {
    const source = `export ${async ? "async " : ""}function* use(x: bigint): ${async ? "AsyncGenerator" : "Generator"}<bigint, bigint, bigint> {
    ${body}
}
function use_returns(x: bigint, sent: bigint, result: bigint): boolean {
    return ${claim};
}
`;
    programs.push({ source, async, fixture });
  };
  add(first + "return y;", same, name);
  add(first + "return x;", same, name + "Broken");
  add(first + `try {
        return ${wait}y;
    } finally {
        yield ${wait}y;
    }`, same, name + "Finally");
  add("return yield " + wait + "(x + 3n);");
  add(first + "if (y) {return y;} else {return x;}", "sent !== 0n ? result === sent : result === x");
  add(first + "yield y; yield x; return y;");
  add(first + "try {return y;} finally {yield x; return 3n;}");
  add(first + "try {return x;} finally {yield y; throw y;}", "true");
  add(first + "try {throw x;} finally {yield x; return y;}");
  add(first + "try {try {return y;} finally {yield y;}} finally {yield x;}");
  add(first + "if (y) {yield y; throw y;} return x;", "result === x");
  add("yield x; return x * x;", "result === x * x");
}

function compile(dir) {
  const files = programs.map(({ source, fixture }, i) => {
    if (fixture && readFileSync(new URL("../async/" + fixture + ".ts", import.meta.url), "utf8") !== source) {
      throw Error("Unexpected generator return fixture " + fixture);
    }
    const stem = join(dir, "returns-" + i);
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

const magnitude = 2n ** 128n + 1n;
const inputs = [-magnitude, -2n, 0n, 1n, 5n, magnitude];
function observe(use, test, x, sent, mode) {
  const generator = use(x);
  const args = [Symbol("first"), sent, 91n, undefined, null, -18n];
  const seen = new Set(), promises = new Set(), rows = [];
  let ended = false, accepted = false;
  function describe(result) {
    if (seen.has(result) || Reflect.ownKeys(result).join() !== "value,done") {
      throw Error("Invalid result shape or identity");
    }
    seen.add(result);
    for (const key of ["value", "done"]) {
      const d = Object.getOwnPropertyDescriptor(result, key);
      if (!d.writable || !d.configurable || !d.enumerable) throw Error("Bad descriptor");
    }
    if (typeof result.done !== "boolean") throw Error("Missing done");
    if (ended) {
      if (result.value !== undefined || !result.done) throw Error("Result after completion");
      return "_";
    }
    if (typeof result.value !== "bigint") throw Error("Expected bigint value");
    if (!result.done) return "+" + result.value;
    ended = true;
    accepted = test(x, sent, result.value);
    return "=" + result.value;
  }
  function raised(reason) {
    if (ended || typeof reason !== "bigint") throw Error("Unexpected exception " + String(reason));
    ended = true;
    return "!" + reason;
  }
  function summary() {
    if (!ended) throw Error("Unfinished fixed generator");
    return accepted + " " + mode + " " + rows.join(",");
  }
  if (mode === "sync") {
    for (const arg of args) {
      let result;
      try {
        result = generator.next(arg);
      } catch (reason) {
        rows.push(raised(reason));
        continue;
      }
      rows.push(describe(result));
    }
    return summary();
  }
  return new Promise((resolve, reject) => {
    let tick = 0, submitted = 0;
    function send() {
      const i = submitted++;
      const promise = generator.next(args[i]);
      if (promises.has(promise)) throw Error("Reused promise");
      promises.add(promise);
      function record(text) {
        rows.push(i + "@" + tick + text);
        if (rows.length === args.length) resolve(summary());
      }
      promise.then(r => record(describe(r)), e => record(raised(e))).catch(reject);
    }
    function marker() {
      if (rows.length === args.length) return;
      if (++tick > 32) return reject(Error("Unresolved request in fixed generator"));
      if (submitted < args.length) send();
      queueMicrotask(marker);
    }
    do send(); while (mode === "queue" && submitted < args.length);
    queueMicrotask(marker);
  });
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-generator-returns-"));
try {
  const files = compile(dir);
  const modeled = runLean("GeneratorReturnCases.lean", files);
  const actual = [];
  for (const [i, stem] of files.entries()) {
    const js = readFileSync(stem + ".js", "utf8");
    writeFileSync(stem + ".mjs", js + "\nexport { use_returns };\n");
    const { use, use_returns } = await import(pathToFileURL(stem + ".mjs"));
    for (const x of inputs) {
      for (const sent of inputs) {
        for (const mode of programs[i].async ? ["queue", "stagger"] : ["sync"]) {
          actual.push(i + " " + x + " " + sent + " " + await observe(use, use_returns, x, sent, mode));
        }
      }
    }
  }
  compare(actual, modeled, "compiled generator histories, supplied next inputs and return assertions");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
