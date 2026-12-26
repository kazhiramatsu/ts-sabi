import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const fixtures = [
  ["assertObject", `export function assertObject(value: unknown): asserts value is object {
    if (value === null) {
        throw new TypeError("null object");
    }
    if (typeof value !== "object" && typeof value !== "function") {
        throw new TypeError("expected object");
    }
}
`, [["assertObject","unknown","object"]]],
  ["assertTruthy", `export function assertPresent(x: unknown): asserts x {
    if (!x) {
        throw x;
    }
}
`, [["assertPresent","unknown","truth"]]],
  ["assertGuard", `function isText(value: unknown): value is string {
    return typeof value === "string";
}

export function assertText(x: unknown): asserts x is string {
    if (!isText(x)) {
        throw new TypeError("expected text");
    }
    if (!x) {
        throw new RangeError("empty text");
    }
}
`, [["isText","unknown","string"],["assertText","unknown","string"]]],
  ["assertFault", `export function assertObject(value: unknown): asserts value is object {
    if (typeof value !== "object" && typeof value !== "function") {
        throw new TypeError("expected object");
    }
}
`, [["assertObject","unknown","object"]]],
  ["assertGuardFault", `function isAmount(x: bigint | number | null): x is bigint | number {
    return typeof x === "bigint";
}

export function assertAmount(x: bigint | number | null): asserts x is bigint | number {
    if (!isAmount(x)) {
        throw new TypeError("expected amount");
    }
}
`, [["isAmount","bigint|number|null","bigint|number"],["assertAmount","bigint|number|null","bigint|number"]]],
  ["assertBothFault", `function isText(x: string | number | null): x is string {
    return x !== null;
}

export function assertText(x: string | number | null): asserts x is string {
    if (!isText(x)) {
        throw "not text";
    }
}
`, [["isText","string|number|null","string"],["assertText","string|number|null","string"]]],
];
const modules = [];
const specs = [];
for (const [name, source, declarations] of fixtures) {
  if (readFileSync(new URL("../objects/" + name + ".ts", import.meta.url), "utf8") !== source) {
    throw Error("Unexpected assertion fixture " + name);
  }
  modules.push(source);
  specs.push(declarations);
}

// Only these pinned modules and fixed variants are executed.
for (const [target, annotations] of [
  ["asserts x", "truth"],
  ["asserts x is string", "string"],
  ["asserts x is object", "object"],
  ["asserts x is never", "never"],
]) {
  for (const body of [
    "if (!x) { throw x; }",
    "if (x == null) throw new TypeError();",
    "if (null === x || undefined === x) { throw new ReferenceError('absent'); }",
    "if (typeof x === 'string') return; throw new TypeError('invalid');",
    "if (x) { return; } else { throw x; }",
    "throw new Error('always');",
    "",
  ]) {
    modules.push("export function test(x: unknown): " + target + " { " + body + " }\n");
    specs.push([["test", "unknown", annotations]]);
  }
}

function belongs(type, x) {
  if (type === "unknown") return true;
  if (type === "truth") return Boolean(x);
  if (type === "object") return x !== null && (typeof x === "object" || typeof x === "function");
  return type.split("|").includes(x === null ? "null" : typeof x);
}

// No object conversion should run. Revocation does not change typeof
// or ToBoolean, even for a callable proxy.
const labels = ["emptyText", "text", "zeroNumber", "number", "zeroBig", "big",
  "falsity", "truth", "symbol", "null", "undef", "object", "fn"];
const revoked = target => {
  const { proxy, revoke } = Proxy.revocable(target, {});
  revoke();
  return proxy;
};
const inputs = ["", "a", 0, 1, 0n, 1n, false, true, Symbol(), null, undefined, {}, () => {},
  NaN, -0, Infinity, -Infinity, Number.MIN_VALUE, 2n ** 180n, -(2n ** 180n),
  "\ud800", "😀", Symbol("s"), [], Object.create(null), class C {}, revoked({}), revoked(() => {})];

function observe(fn, x) {
  let value;
  try {
    value = fn(x);
  } catch (e) {
    if (Object.is(e, x)) return ["argument", false];
    if (typeof e === "string") return ["text=" + e, false];
    if (e instanceof Error) return [e.constructor.name + "=" + e.message, false];
    throw e;
  }
  if (value === undefined) return ["undefined", true];
  if (typeof value === "boolean") return ["bool=" + value, value];
  throw Error("Unexpected assertion result");
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-assert-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = modules.map((source, i) => {
    const stem = join(dir, "assert" + i);
    writeFileSync(stem + ".ts", source);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("AssertionCases.lean", stems);
  const actual = [];
  for (const [i, stem] of stems.entries()) {
    const code = readFileSync(stem + ".mjs", "utf8");
    const roles = specs[i];
    const publicName = roles.at(-1)[0];
    const original = await import(pathToFileURL(stem + ".mjs"));
    if (Object.keys(original).join() !== publicName) throw Error("Unexpected private export");
    // The private helper is accessed directly only in this inspection copy.
    const extra = roles.length === 2 ? "\nexport { " + roles[0][0] + " };" : "";
    writeFileSync(stem + "-inspection.mjs", code + extra);
    const probe = await import(pathToFileURL(stem + "-inspection.mjs"));
    const reports = [];
    let valid = true;
    for (const [name, domain, target] of roles) {
      const privateGuard = name !== publicName;
      const lines = [];
      let verdict = "ok";
      for (const [j, x] of inputs.entries()) {
        const [result, answer] = observe(probe[name], x);
        if (!privateGuard && observe(original[name], x)[0] !== result) throw Error("Probe changed result");
        const inside = belongs(domain, x);
        const expected = belongs(target, x);
        if (inside && (privateGuard ? answer !== expected : answer && !expected) && verdict === "ok") {
          if (j >= labels.length) throw Error("Missing representative");
          verdict = [privateGuard, labels[j], answer, expected].join(" ");
          valid = false;
        }
        lines.push([stem, name, j, inside, expected, result].join(" "));
      }
      reports.push([stem, name, verdict].join(" "), ...lines);
    }
    actual.push([stem, roles.length, valid].join(" "), ...reports);
  }
  compare(actual, modeled, "assertion observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
