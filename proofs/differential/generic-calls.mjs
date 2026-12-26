import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
// Only these fixed modules are compiled and executed.
const fixtures = [
  ["calls", `export function twice<A>(first: A): A {
    return wrap(first);
}

export function identity<T>(x: T): T {
    return x;
}

export function wrap<U>(value: U): U {
    return identity(value);
}

export function asBig<T extends string | bigint>(x: T): (T & bigint) | null {
    if (typeof x === "bigint") {
        return x;
    }
    return null;
}

export function forwarded<K extends bigint>(value: K): bigint | null {
    return asBig(value);
}
`, ["twice", "identity", "wrap", "asBig", "forwarded"], []],
  ["callsFault", `export function through<T extends bigint>(x: T): T {
    return wrap(x);
}

export function forged<T extends bigint>(x: T): T {
    return 1n as T;
}

export function wrap<U extends bigint>(value: U): U {
    return forged(value);
}

export function broad<A extends bigint>(x: A): bigint {
    return forged(x);
}

export function keep<T>(x: T): T {
    return x;
}
`, ["through", "forged", "wrap", "broad", "keep"], ["through", "forged", "wrap"]],
  ["signedZero", `export function forwarded<T extends number>(x: T): T {
    return stabilize(x);
}

export function stabilize<T extends number>(x: T): T {
    if (x) {
        return x;
    }
    return 0 as T;
}

export function widened<T extends number>(x: T): number {
    return stabilize(x);
}
`, ["forwarded", "stabilize", "widened"], ["forwarded", "stabilize"]],
];

for (const [name, source] of fixtures) {
  if (readFileSync(new URL("../generics/" + name + ".ts", import.meta.url), "utf8") !== source) {
    throw Error("Unexpected generic call fixture " + name);
  }
}

function revoked(target) {
  const { proxy, revoke } = Proxy.revocable(target, {});
  revoke();
  return proxy;
}

const values = [undefined, null, NaN, -0, 1, 0n, 1n, -1n, "", "a", "b", false, true,
  Symbol("id"), Symbol("id"), {}, () => {}, revoked({}), revoked(() => {}),
  0, Infinity, -Infinity, Number.MIN_VALUE, -Number.MIN_VALUE, 2n ** 200n, -(2n ** 200n),
  "\uD800", "\uDC00", "\uD83D\uDE80"];
const calls = [[], ...values.flatMap(x => [[x], [x, 1n, x], [x, values[17]], [x, values[18]]])];
const primitive = x => x === null || (typeof x !== "object" && typeof x !== "function");

async function inspect(path, keys, failures, actual) {
  const stem = basename(path);
  const module = await import(pathToFileURL(path + ".mjs"));
  if (Object.keys(module).length !== keys.length) throw Error("Export count mismatch");
  actual.push([stem, keys.length, failures.length === 0].join(" "));
  for (const name of keys) {
    const fn = module[name];
    actual.push([stem, name, fn.length, !failures.includes(name)].join(" "));
    if (failures.includes(name)) {
      const x = stem === "signedZero" ? -0 : 0n;
      const y = fn(x);
      if (Object.is(y, x)) throw Error("The singleton counterexample did not reproduce");
      actual.push([stem, name, "witness", true, values.findIndex(v => Object.is(v, x)),
        values.findIndex(v => Object.is(v, y))].join(" "));
    }
    for (const [i, args] of calls.entries()) {
      const out = fn(...args);
      const value = values.findIndex(x => Object.is(x, out));
      if (value < 0 || !Object.is(fn(...args), out)) throw Error("Unknown or unstable result");
      actual.push([stem, name, i, args.length, args.every(primitive), value].join(" "));
    }
  }
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-generic-calls-"));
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
  const modeled = runLean("GenericCallCases.lean", stems);
  const actual = [];
  for (const [i, stem] of stems.entries()) await inspect(stem, fixtures[i][2], fixtures[i][3], actual);
  compare(actual, modeled, "generic call observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
