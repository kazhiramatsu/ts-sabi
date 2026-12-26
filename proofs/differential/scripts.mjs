import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Only these fixed sources and the local combinations below are executed.
const fixtures = [
  ["scriptSpec", `export function sequence(x: bigint): bigint {
    const source = { value: x };
    const ledger = { value: 2n };
    const audit = { value: 0n };
    const box = {
        get value(): bigint {
            audit.value = 10n * audit.value + 1n;
            return ledger.value;
        },
        set value(v: bigint) {
            audit.value = 10n * audit.value + 2n;
            ledger.value = v + 1n;
        }
    };
    const alias = box;
    Object.assign(box, source, alias);
    alias.value += source.value;
    return box.value;
}

function sequence_ensures(x: bigint, result: bigint | undefined, threw: boolean, reason: bigint | undefined, ledger: bigint, audit: bigint): boolean {
    return !threw && reason === undefined && result === ledger && ledger === 2n * x + 3n && audit === 212121n;
}
`, true],
  ["scriptPartial", `export function partial(x: bigint): bigint {
    const first = { value: x + 5n };
    const balance = { value: 1n };
    const audit = { value: 0n };
    const bad = {
        get value(): bigint {
            audit.value = 10n * audit.value + 7n;
            throw balance.value - x;
        }
    };
    const sink = {
        get value(): bigint {
            return balance.value;
        },
        set value(v: bigint) {
            audit.value = 10n * audit.value + 8n;
            balance.value = 2n * v;
        }
    };
    try {
        Object.assign(sink, first, bad, first);
    } finally {
        audit.value = 10n * audit.value + 9n;
        balance.value -= 2n;
    }
    return 0n;
}

function partial_ensures(x: bigint, result: bigint | undefined, threw: boolean, reason: bigint | undefined, audit: bigint, balance: bigint): boolean {
    return threw && result === undefined && reason === x + 10n && balance === 2n * x + 8n && audit === 879n;
}
`, true],
  ["scriptFinally", `export function settle(x: bigint): bigint {
    const state = { value: x };
    const audit = { value: 0n };
    const sink = {
        get value(): bigint {
            return state.value;
        },
        set value(v: bigint) {
            audit.value = 10n * audit.value + 1n;
            state.value += v;
            throw state.value;
        }
    };
    try {
        try {
            sink.value = x + 1n;
        } finally {
            audit.value = 10n * audit.value + 2n;
        }
    } catch {
        audit.value = 10n * audit.value + 3n;
        return state.value;
    } finally {
        state.value += 4n;
        audit.value = 10n * audit.value + 4n;
    }
    return 0n;
}

function settle_ensures(x: bigint, result: bigint | undefined, threw: boolean, reason: bigint | undefined, audit: bigint, state: bigint): boolean {
    return !threw && result === state - 4n && reason === undefined && state === 2n * x + 5n && audit === 1234n;
}
`, true],
  ["scriptReadonly", `export function blocked(x: bigint): bigint | undefined {
    const state = { value: x };
    const audit = { value: 0n };
    const source = {
        get value(): bigint {
            audit.value += 1n;
            state.value -= 7n;
            return state.value;
        }
    };
    const target = {
        get value(): bigint {
            audit.value += 2n;
            return x;
        }
    };
    Object.assign(target, source);
    audit.value += 4n;
    return x;
}

function blocked_ensures(x: bigint, result: bigint | undefined, threw: boolean, reason: bigint | undefined, state: bigint, audit: bigint): boolean {
    return threw && reason === undefined && result === undefined && state === x - 7n && audit === 1n;
}
`, true],
  ["scriptOverride", `export function replace(x: bigint): bigint {
    const a = { value: x };
    const b = { value: 2n * x };
    try {
        a.value += b.value;
        throw a.value;
    } finally {
        b.value -= x;
        return b.value;
    }
}

function replace_ensures(x: bigint, result: bigint | undefined, threw: boolean, reason: bigint | undefined, a: bigint, b: bigint): boolean {
    return !threw && result === x && reason === undefined && a + b === 4n * x;
}
`, true],
  ["scriptFault", `export function wrong(x: bigint): bigint {
    const state = { value: x };
    const box = {
        get value(): bigint {
            state.value += x;
            throw state.value;
        }
    };
    return box.value;
}

function wrong_ensures(x: bigint, result: bigint | undefined, threw: boolean, reason: bigint | undefined, state: bigint): boolean {
    return threw && reason === x && result === undefined && state === 2n * x;
}
`, false],
  ["scriptDrop", `export function consume(x: bigint): bigint | undefined {
    const state = { value: x };
    const source = {
        get value(): bigint {
            state.value += 1n;
            throw x;
        }
    };
    try {
        source.value;
        return x;
    } catch {
        state.value += 2n;
    }
}

function consume_ensures(x: bigint, result: bigint | undefined, threw: boolean, reason: bigint | undefined, state: bigint): boolean {
    return !threw && result === undefined && reason === undefined && state === x + 3n;
}
`, true],
];

const scripts = [];
for (const [name, source] of fixtures) {
  if (readFileSync(new URL("../objects/" + name + ".ts", import.meta.url), "utf8") !== source) {
    throw Error("Unexpected script fixture " + name);
  }
  scripts.push(source);
}

// Vary aliasing, getter and setter failures, abrupt transfer and cleanup.
// Include pending returns, replaced exceptions, rethrows and fall-through.
const targets = ["first", "source", "readonly", "setter", "reject"];
const operations = [
  "Object.assign(alias, first, source, alias);",
  "Object.assign(target, alias, second, source, first);",
  "Object.assign(second, target, source, target);",
  "second.value = source.value - alias.value;",
  "target.value += alias.value + source.value;",
  "source.value; alias.value = second.value - first.value;",
  "first.value += source.value; Object.assign(target, second, first);",
];
const post = ["threw", "!threw", "result === x", "reason === undefined", "first === x",
  "second === 2n * x", "audit === 0n", "result === first + second"];
const actions = [
  op => op,
  op => "try { " + op + " } catch { audit.value += 5n; }",
  op => "try { " + op + " } finally { second.value -= x; }",
  op => "try { " + op + " return first.value; } finally { first.value += 7n; }",
  op => "try { " + op + " throw second.value; } catch { return source.value; }",
  op => "try { " + op + " } finally { throw audit.value; }",
  op => "try { " + op + " throw x; } finally { return second.value; }",
  op => "try { try { " + op + " } finally { audit.value += 4n; } } " +
    "catch { throw audit.value; } finally { first.value -= x; }",
];

function generate(target, fail, body, spec) {
  let dst = target;
  if (target !== "first" && target !== "source") {
    const setter = target === "readonly" ? "" :
      ",\n        set value(v: bigint) {\n" +
      "            audit.value = 10n * audit.value + 3n;\n" +
      "            first.value += v;\n" +
      (target === "reject" ? "            throw first.value - x;\n" : "") +
      "        }";
    dst = "{\n        get value(): bigint {\n" +
      "            audit.value = 10n * audit.value + 2n;\n" +
      "            return first.value + x;\n" +
      "        }" + setter + "\n    }";
  }
  return `export function execute(x: bigint): bigint {
    const first = { value: x };
    const second = { value: 2n * x };
    const audit = { value: 0n };
    const source = {
        get value(): bigint {
            audit.value = 10n * audit.value + 1n;
            first.value += 3n;
            ${fail ? "throw" : "return"} first.value - second.value;
        }
    };
    const target = ${dst};
    const alias = target;
    ${body}
    return first.value + second.value;
}
function execute_ensures(x: bigint, result: bigint | undefined, threw: boolean, reason: bigint | undefined, audit: bigint, second: bigint, first: bigint): boolean {
    return ${spec};
}
`;
}

for (const target of targets) {
  for (const fail of [false, true]) {
    for (const op of operations) {
      if ((target === "source" || target === "readonly") &&
          (op.includes("target.value +=") || op.includes("alias.value ="))) continue;
      for (const action of actions) {
        scripts.push(generate(target, fail, action(op), post[scripts.length % post.length]));
      }
    }
  }
}

// A second copy of the emitted module retains references to data cells
// and records method entry. No properties on the objects are changed.
// Check the receiver directly against the original lexical binding.
function instrument(code, name) {
  const parameterText = code.match(/function \w+_ensures\(([^)]*)\)/)[1];
  const watched = parameterText.split(", ").slice(4);
  let index = -1;
  let owner;
  const traced = code.split("\n").map(line => {
    const data = line.match(/^    const (\w+) = \{ value: .* \};$/);
    if (data) return line + " __cells." + data[1] + " = " + data[1] + ";";
    const object = line.match(/^    const (\w+) = \{$/);
    if (object) { owner = object[1]; index++; }
    const get = line.includes("get value() {");
    const set = line.includes("set value(v) {");
    if (!get && !set) return line;
    const ref = 4 * index + 3;
    const value = get ? '"get:' + (ref + 1) + ':' + ref + '"' :
      '"set:' + (ref + 2) + ':' + ref + ':" + v';
    return line + " if (this !== " + owner + ") throw Error('Unexpected receiver');" +
      " __log.push(" + value + ");";
  }).join("\n");
  const read = watched.map(id => "__cells." + id + ".value").join(", ");
  return "const __cells = {}; export const __log = [];\n" + traced +
    "\nexport const cells = () => [" + read + "]; export { " + name + "_ensures as test };\n";
}

function invoke(fn, x) {
  try { return [fn(x), false, undefined]; }
  catch (reason) {
    if (reason instanceof TypeError) return [undefined, true, undefined];
    if (typeof reason !== "bigint") throw reason;
    return [undefined, true, reason];
  }
}

const inputs = [-(2n ** 160n), -11n, -1n, 0n, 1n, 7n, 2n ** 160n];
const dir = mkdtempSync(join(tmpdir(), "ts-verify-scripts-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = scripts.map((ts, i) => {
    const stem = join(dir, "script" + i);
    writeFileSync(stem + ".ts", ts);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("ScriptCases.lean", stems);
  const actual = [];
  for (const [i, stem] of stems.entries()) {
    const code = readFileSync(stem + ".mjs", "utf8");
    const name = code.match(/export function (\w+)\(/)[1];
    const original = await import(pathToFileURL(stem + ".mjs"));
    writeFileSync(stem + "-observed.mjs", instrument(code, name));
    const probe = await import(pathToFileURL(stem + "-observed.mjs"));
    let every = true;
    const lines = [];
    for (const x of inputs) {
      probe.__log.length = 0;
      const out = invoke(original[name], x);
      const debug = invoke(probe[name], x);
      if (out.some((v, j) => v !== debug[j])) throw Error("Trace changed the completion.");
      const cells = probe.cells();
      const holds = probe.test(x, ...out, ...cells);
      every &&= holds;
      lines.push([stem, x, ...out.map(String), "[" + cells.join(",") + "]", holds,
        "[" + probe.__log.join(",") + "]"].join(" "));
    }
    if (i < fixtures.length && fixtures[i][2] !== every) throw Error("Unexpected fixture verdict.");
    actual.push(stem + " verify " + every, ...lines);
  }
  compare(actual, modeled, "object script observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
