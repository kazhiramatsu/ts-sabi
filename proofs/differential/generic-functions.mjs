import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const fixtures = [
  ["generic", `export function identity<T>(x: T): T {
    return x;
}

export function asBig<T extends bigint | string>(x: T): (T & bigint) | null {
    if (typeof x === "bigint") {
        return x;
    }
    return null;
}

export function optional<T extends object>(x: T | undefined): T | undefined {
    return x;
}

export function classify<T extends string | number | object>(x: T): string {
    return typeof x;
}
`, [
    ["identity", "unknown", "T", "T"],
    ["asBig", "bigint | string", "T", "(T & bigint) | null"],
    ["optional", "object", "T | undefined", "T | undefined"],
    ["classify", "string | number | object", "T", "string"],
  ]],
  ["genericFault", `export function overwrite<T extends bigint>(x: T): T {
    return 1n as T;
}

export function replace<T extends string>(x: T): T {
    if (x) {
        return "a" as T;
    }
    return x;
}

export function forge<T extends object>(x: T): T {
    return 0n as unknown as T;
}

export function forget<T>(x: T | undefined): T {
    return x as T;
}

export function unchanged<T extends bigint>(x: T): T {
    return x as T;
}
`, [
    ["overwrite", "bigint", "T", "T"],
    ["replace", "string", "T", "T"],
    ["forge", "object", "T", "T"],
    ["forget", "unknown", "T | undefined", "T"],
    ["unchanged", "bigint", "T", "T"],
  ]],
];

for (const [name, source] of fixtures) {
  if (readFileSync(new URL("../generics/" + name + ".ts", import.meta.url), "utf8") !== source) {
    throw Error("Unexpected generic function fixture " + name);
  }
}

// These additional sources and their semantic specifications are fixed.
// The runtime check never executes user-supplied modules.
const probes = [
  ["zero", "number", "T", "T", "return 0 as T;"],
  ["one", "number", "T", "T", "if (x) return 1 as T; return x;"],
  ["constant", "bigint", "T", "T", "if (x) return 1n as T; return x;"],
  ["keepFalse", "boolean", "T", "T", "if (!x) return false as T; return x;"],
  ["empty", "string", "T", "T", 'if (!x) return "" as T; return x;'],
  ["unknownValue", "unknown", "T", "T", "return true as any;"],
  ["objectValue", "object", "T", "T", "return x as unknown as T;"],
  ["fallback", "string", "T | null", "T | string", 'return x ?? "missing";'],
  ["forged", "bigint", "T | undefined", "T", "return (x ?? -7n) as T;"],
  ["narrow", "unknown", "T", "T | undefined", 'if (typeof x === "function") return undefined; return x;'],
  ["truth", "unknown", "T", "boolean", "return !!x;"],
  ["omit", "symbol", "T", "T", "return undefined as unknown as T;"],
  ["none", "unknown", "T | null", "T", "return x as T;"],
];
const probeSource = probes.map(([name, upper, arg, out, body]) =>
  `export function ${name}<T extends ${upper}>(x: ${arg}): ${out} { ${body} }\n`).join("");
fixtures.push(["probes", probeSource, probes]);

const revoked = target => {
  const pair = Proxy.revocable(target, {});
  pair.revoke();
  return pair.proxy;
};
const samples = ["emptyText", "text", "zeroNumber", "number", "zeroBig", "big", "falsity",
  "truth", "symbol", "null", "undef", "object", "fn"];
const inputs = ["", "a", 0, 1, 0n, 1n, false, true, Symbol(), null, undefined, {}, () => {},
  NaN, -0, Infinity, -Infinity, Number.MIN_VALUE, 2n ** 180n, -(2n ** 180n),
  "\ud800", "😀", Symbol("s"), [], Object.create(null), class C {}, revoked({}), revoked(() => {})];


const second = inputs.slice(0, samples.length);
second[1] = "b";
second[2] = -0;
second[3] = -1;
second[5] = -1n;
second[8] = Symbol("alternate");
second[11] = {};
second[12] = () => {};
const ids = new Map([[inputs[8], 0], [inputs[11], 0], [inputs[12], 0], [inputs[22], 123],
  [second[8], 1], [second[11], 1], [second[12], 1]]);
for (let i = 23; i < inputs.length; i++) ids.set(inputs[i], i - 21);

function render(value) {
  if (value === null) return "null";
  if (value === undefined) return "undef";
  if (typeof value === "number") {
    if (Number.isNaN(value)) return "num NaN";
    if (Object.is(value, -0)) return "num -0";
    const bits = new DataView(new ArrayBuffer(8));
    bits.setFloat64(0, Math.abs(value));
    return "num " + (value < 0 ? "-" : "") + bits.getBigUint64(0);
  }
  if (typeof value === "bigint") return "big " + value;
  if (typeof value === "boolean") return "bool " + Number(value);
  if (typeof value === "string") {
    return ["text", value.length, ...Array.from({ length: value.length }, (_, i) => value.charCodeAt(i))].join(" ");
  }
  if (!ids.has(value)) throw Error("Unexpected fresh identity");
  return typeof value + " " + ids.get(value);
}

function contains(type, value, inParameter) {
  // The signatures of the pinned functions above are the entire grammar here.
  return type.split(" | ").some(part => {
    if (part === "T") return inParameter;
    if (part === "(T & bigint)") return inParameter && typeof value === "bigint";
    if (part === "unknown") return true;
    if (part === "object") return value !== null && ["object", "function"].includes(typeof value);
    if (part === "null") return value === null;
    if (!["string", "bigint", "number", "boolean", "symbol", "undefined"].includes(part)) {
      throw Error("Unexpected type " + part);
    }
    return typeof value === part;
  });
}

async function inspect(path, declarations, actual) {
  const stem = basename(path);
  const mod = await import(pathToFileURL(path + ".mjs"));
  if (Object.keys(mod).length !== declarations.length) throw Error("Unexpected export count");
  const reports = [];
  let all = true;
  for (const [name, upper, arg, result] of declarations) {
    const fn = mod[name];
    if (typeof fn !== "function" || fn.length !== 1) throw Error("Invalid export");
    const lines = [];
    let status = "ok";
    for (const [i, label] of samples.entries()) {
      for (const alt of [false, true]) {
        const x = alt ? second[i] : inputs[i];
        const y = fn(x);
        const text = render(y);
        if (!Object.is(y, fn(x))) throw Error("Inconsistent result on repeated call");
        for (const singleton of [false, true]) {
          const valid = !singleton || contains(upper, x, false);
          const inside = contains(arg, x, singleton);
          const holds = contains(result, y, singleton && Object.is(x, y));
          lines.push([stem, name, label, alt, singleton, valid, inside, holds, text].join(" "));
          if (valid && inside && !holds && status === "ok") {
            status = [label, alt, singleton, text].join(" ");
            all = false;
          }
        }
      }
    }
    for (const [i, x] of inputs.slice(samples.length).entries()) {
      lines.push([stem, name, "extra", i, render(fn(x))].join(" "));
    }
    reports.push([stem, name, status].join(" "), ...lines);
  }
  actual.push([stem, declarations.length, all].join(" "), ...reports);
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-generics-"));
try {
  const types = join(dir, "empty");
  mkdirSync(types);
  const stems = fixtures.map(([name, source]) => {
    const path = join(dir, name);
    writeFileSync(path + ".ts", source);
    return path;
  });
  run(compiler, ["--ignoreConfig", "--singleThreaded", "--strict", "--noEmitOnError",
    "--target", "esnext", "--module", "esnext", "--moduleDetection", "force", "--noResolve",
    "--removeComments", "--typeRoots", types, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("GenericFunctionCases.lean", stems);
  const actual = [];
  for (const [i, stem] of stems.entries()) await inspect(stem, fixtures[i][2], actual);
  compare(actual, modeled, "generic function observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
