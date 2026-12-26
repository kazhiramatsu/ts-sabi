import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const cell = String.raw`interface Cell {
    value?: bigint;
}

export function drop(target: Cell): boolean {
    return delete target.value;
}
`;
const bag = String.raw`interface Bag {
    [key: string | symbol]: bigint | undefined;
}

export function remove(target: Bag, key: string | symbol): boolean {
    return Reflect.deleteProperty(target, key);
}
`;
for (const [name, fixture] of [["delete", cell], ["deleteReflect", bag]]) {
  if (readFileSync(new URL("../objects/" + name + ".ts", import.meta.url), "utf8") !== fixture) {
    throw Error("Unexpected deletion fixture.");
  }
}
const sources = [
  cell, bag,
  cell.replace("target.value", "target['value']"),
  cell.replace("delete target.value", "Reflect.deleteProperty(target, 'value')"),
  bag.replace("Reflect.deleteProperty(target, key)", "delete target[key]"),
  bag.replace("Reflect.deleteProperty(target, key)", "delete (target[key])"),
];

// Three symbols share a description but have distinct identities.
const inputs = [
  "value", "0", "10", "4294967294", "4294967295", "-0", "01", "", "constructor",
  "__proto__", "toString", "hasOwnProperty", "\uD800", "\uD83D\uDE00", Symbol("v"), Symbol("v"),
];
const prefix = ["p", Symbol("v"), "7"];
const suffix = ["q", Symbol("w"), "2"];
const names = [...inputs, ...prefix, ...suffix];

function observe(fn, key, n) {
  const calls = [];
  const hooks = Array.from({ length: 7 }, (_, id) => function () {
    calls.push(id + "@" + value(this));
    if (id === 6) throw 6n;
    return BigInt(1000 + id);
  });
  const parent = Object.create(null);
  const inherited = [
    null,
    { value: 2n ** 130n, enumerable: true },
    { value: undefined, writable: true },
    { get: undefined, set: hooks[3], enumerable: true },
    { get: hooks[2], set: hooks[3], enumerable: true },
    { get: hooks[6] },
  ][Math.floor(n / 28)];
  if (inherited) Object.defineProperty(parent, key, inherited);

  const target = Object.create(parent);
  const own = [
    null, { value: -7n }, { value: 8n, writable: true }, { value: undefined },
    { get: undefined, set: undefined }, { get: hooks[4], set: hooks[5] }, { get: hooks[6] },
  ][n % 7];
  for (const k of prefix) Object.defineProperty(target, k, { value: 1n });
  if (own) Object.defineProperty(target, key, {
    ...own, enumerable: n % 2 === 0, configurable: Math.floor(n / 7) % 2 === 0,
  });
  for (const k of suffix) Object.defineProperty(target, k, { value: 1n });
  if (Math.floor(n / 14) % 2 !== 0) Object.preventExtensions(target);

  function value(x) {
    if (x === target) return "target";
    if (x === undefined) return "u";
    if (typeof x === "bigint" || typeof x === "boolean") return String(x);
    throw Error("Unexpected value.");
  }
  function outcome(op) {
    try {
      return value(op());
    } catch (e) {
      if (e instanceof TypeError) return "TypeError";
      if (typeof e === "bigint") return "throw" + e;
      throw e;
    }
  }
  function descriptor(obj) {
    const d = Object.getOwnPropertyDescriptor(obj, key);
    if (!d) return "-";
    const method = f => f === undefined ? "u" : hooks.indexOf(f);
    const kind = "value" in d ? ["d", value(d.value), d.writable] : ["a", method(d.get), method(d.set)];
    return [...kind, d.enumerable, d.configurable].join(":");
  }
  function render() {
    const keys = Reflect.ownKeys(target).map(k => names.indexOf(k)).join(",");
    return [descriptor(target), descriptor(parent), Object.isExtensible(target),
      keys, Object.getPrototypeOf(target) === parent].join("/");
  }

  const before = render();
  const first = outcome(() => fn(target, key));
  const after = render();
  const second = outcome(() => fn(target, key));
  const repeated = render();
  if (calls.length) throw Error("Deletion invoked a callback.");
  const read = outcome(() => target[key]);
  const restore = outcome(() => Reflect.defineProperty(target, key, { value: 99n, configurable: true }));
  return [before, first, after, second, repeated, read, restore, render(), "[" + calls.join(",") + "]"].join(" ");
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-delete-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = sources.map((source, i) => {
    const stem = join(dir, "delete" + i);
    writeFileSync(stem + ".ts", source);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");

  const modeled = runLean("DeleteCases.lean", stems);
  const actual = [];
  for (const stem of stems) {
    const mod = await import(pathToFileURL(stem + ".mjs"));
    const fn = mod.drop ?? mod.remove;
    for (const key of fn.length === 2 ? inputs : ["value"]) {
      for (let n = 0; n < 168; n++) {
        actual.push([stem, names.indexOf(key), n, observe(fn, key, n)].join(" "));
      }
    }
  }
  compare(actual, modeled, "compiled delete/Reflect.deleteProperty cases");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
