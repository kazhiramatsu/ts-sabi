import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const fixtures = [
  ["route", `export function route(text: string): string;
export function route(amount: bigint): bigint;
export function route(count: number | boolean): boolean;
export function route(handle: symbol | object): object | symbol;
export function route(missing: null | undefined): null;
export function route(value: unknown): unknown {
    if (typeof value === "number" || typeof value === "boolean") {
        return !!value;
    }
    if (value == null) {
        return null;
    }
    return value;
}
`],
  ["overlap", `export function describe(x: null | undefined): string;
export function describe(x: bigint): bigint;
export function describe(x: object & unknown): string;
export function describe(x: unknown): string | bigint;
export function describe(x: unknown): string | bigint {
    if (typeof x === "bigint") {
        return x;
    }
    if (x === null || x === undefined) {
        return "missing";
    } else {
        return typeof x;
    }
}
`],
  ["fault", `export function faulty(x: string): string;
export function faulty(x: bigint): bigint;
export function faulty(x: object): object;
export function faulty(x: null | undefined): number;
export function faulty(x: number | boolean): boolean;
export function faulty(x: symbol): symbol;
export function faulty(x: unknown): unknown {
    if (typeof x === "string" && !x) {
        return false;
    }
    if (typeof x === "bigint" && !x) {
        return "zero";
    }
    if (typeof x === "function") {
        return null;
    }
    if (x == null) {
        return -7n;
    }
    if (typeof x === "number" || typeof x === "boolean") {
        return !!x;
    }
    return x;
}
`],
];

const modules = fixtures.map(([name, source]) => {
  if (readFileSync(new URL("../overloads/" + name + ".ts", import.meta.url), "utf8") !== source) {
    throw Error("Unexpected overload fixture " + name);
  }
  return [name, source];
});

// The additional programs exercise argument identity, typeof, truthiness,
// literals, nullish values and overlapping signatures on one runtime body.
for (const [i, answer] of [
  "x", "0", "1", "0n", "-1208925819614629174706176n", '""', '"ok"', "true",
  "false", "null", "undefined", "typeof x", "!x", "!!x", 'typeof x === "function"',
  "x != null", '(typeof x === "bigint" || x === null)',
].entries()) {
  const test = [
    "x", "!x", "x == null", "x === undefined",
    'typeof x !== "object" || x === null', 'typeof x === "function" && x',
  ][i % 6];
  const source = `export function take(x: object): object;
export function take(x: string | bigint): string | bigint;
export function take(x: number | boolean | symbol): boolean;
export function take(x: unknown): unknown {
    if (${test}) { return ${answer}; }
    return x;
}
`;
  modules.push(["case" + i, source]);
}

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

const ids = new Map([[inputs[8], 0], [inputs[11], 0], [inputs[12], 0], [inputs[22], 123]]);
for (let i = 23; i < inputs.length; i++) ids.set(inputs[i], i - 22);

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

// Only the simple unparenthesized unions/intersections in these fixtures.
function holds(spec, value) {
  return spec.split(" | ").some(group => group.split(" & ").every(type => {
    if (type === "unknown") return true;
    if (type === "object") return value !== null && ["object", "function"].includes(typeof value);
    if (type === "null") return value === null;
    if (!["string", "number", "bigint", "boolean", "symbol", "undefined"].includes(type)) {
      throw Error("Unexpected type " + type);
    }
    return typeof value === type;
  }));
}

async function inspect(path, actual) {
  const stem = basename(path);
  const source = readFileSync(path + ".ts", "utf8");
  const declarations = [...source.matchAll(/^export function (\w+)\(\w+: ([\w |&]+)\): ([\w |&]+?)(;| \{)$/gm)];
  if (declarations.length < 2 || declarations.at(-1)[4] !== " {") throw Error("Missing implementation");
  const mod = await import(pathToFileURL(path + ".mjs"));
  const [name] = Object.keys(mod);
  if (Object.keys(mod).length !== 1 || mod[name].length !== 1) throw Error("Unexpected runtime interface");
  const values = inputs.map(x => mod[name](x));
  const reports = [];
  let ok = true;
  for (const [i, [, fn, domain, target, end]] of declarations.entries()) {
    if (fn !== name) throw Error("Declaration and export disagree");
    const key = name + "." + (end === ";" ? i + 1 : "implementation");
    const lines = [];
    let reason = "ok";
    for (const [j, x] of inputs.entries()) {
      const accepted = holds(domain, x);
      const result = holds(target, values[j]);
      const printed = render(values[j]);
      lines.push([stem, key, j, accepted, result, printed].join(" "));
      if (accepted && !result && reason === "ok") {
        if (j >= samples.length) throw Error("Missed case in partition");
        reason = samples[j] + " " + printed;
        ok = false;
      }
    }
    reports.push([stem, key, reason].join(" "), ...lines);
  }
  actual.push([stem, declarations.length, ok].join(" "), ...reports);
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-overloads-"));
try {
  const types = join(dir, "empty");
  mkdirSync(types);
  const stems = modules.map(([name, source]) => {
    const path = join(dir, name);
    writeFileSync(path + ".ts", source);
    return path;
  });
  run(compiler, ["--ignoreConfig", "--singleThreaded", "--strict", "--noEmitOnError",
    "--target", "esnext", "--module", "esnext", "--moduleDetection", "force", "--noResolve",
    "--removeComments", "--typeRoots", types, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("OverloadCases.lean", stems);
  const actual = [];
  for (const stem of stems) await inspect(stem, actual);
  compare(actual, modeled, "overload observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
