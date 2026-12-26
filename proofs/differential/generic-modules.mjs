import { mkdirSync, mkdtempSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
// Only these two fixed modules are compiled and executed.
const fixtures = [
  ["mixed", `export function id<T>(value: T): T {
    return value;
}

export function coalesce<T, U>(x: T | undefined, y: U): T | U {
    return x ?? y;
}

export function asBig<T extends string | bigint>(x: T): (T & bigint) | null {
    if (typeof x === "bigint") {
        return x;
    }
    return null;
}

export function choose<T, U>(x: T, y: U): T | U {
    if (x && typeof y !== "undefined") {
        return y;
    }
    return x;
}
`, ["id", "coalesce", "asBig", "choose"], []],
  ["mixedFault", `export function swapped<T extends string, U extends string>(x: T, y: U): T {
    if (x && y) {
        return y as unknown as T;
    }
    return x;
}

export function overwrite<T extends bigint>(value: T): T {
    return 1n as T;
}

export function first<T, U>(x: T, y: U): T {
    return x;
}

export function unchanged<T>(value: T): T {
    return value;
}
`, ["swapped", "overwrite", "first", "unchanged"],
    ["swapped", "overwrite"]],
];

function revoked(target) {
  const { proxy, revoke } = Proxy.revocable(target, {});
  revoke();
  return proxy;
}

const values = [undefined, null, NaN, -0, 1, 0n, 1n, -1n, "", "a", "b", false, true,
  Symbol("id"), Symbol("id"), {}, () => {}, revoked({}), revoked(() => {})];
const calls = [[], ...values.flatMap(x => [[x], ...values.flatMap(y => [[x, y], [x, y, x]])])];
const primitive = x => x === null || (typeof x !== "object" && typeof x !== "function");

async function inspect(path, keys, failures, actual) {
  const stem = basename(path);
  const module = await import(pathToFileURL(path + ".mjs"));
  if (Object.keys(module).length !== keys.length) throw Error("Export count mismatch");
  actual.push([stem, keys.length, failures.length === 0].join(" "));
  for (const name of keys) {
    const fn = module[name];
    actual.push([stem, name, fn.length, !failures.includes(name)].join(" "));
    for (const [i, args] of calls.entries()) {
      const out = fn(...args);
      const value = values.findIndex(x => Object.is(x, out));
      if (value < 0 || !Object.is(fn(...args), out)) throw Error("Unknown or unstable result");
      actual.push([stem, name, i, args.length, args.every(primitive), value].join(" "));
    }
  }
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-generic-modules-"));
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
  const modeled = runLean("GenericModuleCases.lean", stems);
  const actual = [];
  for (const [i, stem] of stems.entries()) await inspect(stem, fixtures[i][2], fixtures[i][3], actual);
  compare(actual, modeled, "mixed generic module observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
