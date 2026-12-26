import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Compile only these fixed declarations. Never execute external input.
const first = `    for await (const v of values(x)) {
        return v;
    }
    return 0n;`;
const sum = `    let total = 0n;
    for await (const v of values(x)) {
        total += v;
    }
    return total;`;
const same = "result === x";
const total = "result === 3n * x + 3n";
function yielding(value) {
  return `    try {
        yield await x;
        yield x + 1n;
        return x;
    } finally {
        yield await (${value});
    }`;
}
function cleanup(early) {
  return `    try {
        yield await x;
        return x;
    } finally {
${early ? "        yield await (x + 1n);\n" : ""}        throw await (x + 2n);
    }`;
}
const fail = cleanup(false);
const yielded = cleanup(true);
const producer = yielding("x + 2n");
const stop = "for await (const v of values(x)) { break; } return 7n;";
const raise = "for await (const v of values(x)) { throw v - 3n; } return 7n;";
const branch = `let total: bigint = x;
    for await (const v of values(x)) {
        if (v < 0n) { continue; }
        total += v;
        if (total > 3n) { break; }
    }
    return total;`;
const programs = [
  [producer, sum, total, "consume", "sum"],
  [yielding("x * x"), sum, total, "consumeBroken", "sum"],
  [yielded, first, same, "consumeFirst", "first"],
  [fail, first, same, "consumeReject", "first"],
  [fail, raise],
  [fail, stop],
  [yielded, raise],
  [yielded, stop, "result === 7n"],
  [fail, "try { " + first + " } catch { return x; }", same],
  ["throw await x;", sum],
  ["throw x;", first],
  ["const sent = yield x; throw sent;", sum],
  ["return await x;", sum, "result === 0n"],
  ["yield await x; return await (x + 1n);", sum, same],
  [producer, branch],
  [producer, "let a = 0n; for await (const v of values(x)) {a -= v;} return a;", "result === -3n * x - 3n"],
  [producer, "let a = 1n; for await (const v of values(x)) {a *= v;} return a;"],
  ["try { yield x; throw x; } finally { yield x + 1n; }", sum],
  ["try { yield x; return x; } finally { return await (x + 1n); }", first, same],
  ["if (x) { yield await x; } return x;", first, same],
  ["try { try { yield x; } finally { throw x + 1n; } } finally { yield x + 2n; }", first, same],
  ["try { yield x; } finally { yield x + 1n; } yield x + 2n; return x;", sum, total],
  ["try { yield x; } finally { yield x + 1n; } yield x + 2n; return x;", first, same],
  [producer, "for await (const v of values(x)) {if (v > 0n) {return v;} else {continue;}} return 0n;"],
];

function compile(dir) {
  const files = programs.map(([body, loop, claim = "true", fixture, name = "use"], i) => {
    const text = `async function* values(x: bigint): AsyncGenerator<bigint, bigint, undefined> {
${body}
}
export async function ${name}(x: bigint): Promise<bigint> {
${loop}
}
function ${name}_ensures(x: bigint, result: bigint): boolean {
    return ${claim};
}
`;
    if (fixture && readFileSync(new URL("../async/" + fixture + ".ts", import.meta.url), "utf8") !== text) {
      throw Error("Unexpected async consumer fixture " + fixture);
    }
    const path = join(dir, "consumer-" + i);
    writeFileSync(path + ".ts", text);
    return path;
  });
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...files.map(path => path + ".ts")]);
  return files;
}

function observe(fn, test, x) {
  return new Promise((resolve, reject) => {
    let tick = 0, done = false;
    fn(x).then(value => {
      if (typeof value !== "bigint") throw Error("Unexpected result");
      done = true;
      resolve(tick + " =" + value + " " + test(x, value));
    }, reason => {
      if (reason !== undefined && typeof reason !== "bigint") throw Error("Unexpected rejection");
      done = true;
      resolve(tick + " !" + String(reason) + " false");
    }).catch(reject);
    function marker() {
      if (done) return;
      if (++tick > 64) return reject(Error("Unresolved consumer in fixed fixture"));
      queueMicrotask(marker);
    }
    queueMicrotask(marker);
  });
}

const magnitude = 2n ** 128n + 1n;
const inputs = [-magnitude, -2n, 0n, 1n, 2n, 5n, magnitude];
const dir = mkdtempSync(join(tmpdir(), "ts-verify-async-consumer-"));
try {
  const files = compile(dir);
  const modeled = runLean("AsyncGeneratorConsumerCases.lean", files);
  const actual = [];
  for (const [i, stem] of files.entries()) {
    const name = programs[i][4] ?? "use";
    const js = readFileSync(stem + ".js", "utf8");
    // The reader checked the unmodified output. Expose the assertion
    // only to the test, after the original consumer has settled.
    writeFileSync(stem + ".mjs", js + "\nexport { " + name + "_ensures };\n");
    const module = await import(pathToFileURL(stem + ".mjs"));
    for (const x of inputs) {
      actual.push(i + " " + x + " " + await observe(module[name], module[name + "_ensures"], x));
    }
  }
  compare(actual, modeled, "compiled async generator consumers, settlements and microtask counts");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
