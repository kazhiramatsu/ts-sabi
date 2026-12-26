import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const dataFixture = String.raw`interface Cell {
    value?: bigint;
}

export function define(target: Cell, value: bigint): Cell {
    return Object.defineProperty(target, "value", {
        value,
        writable: false,
        enumerable: true,
        configurable: false
    });
}
`;
const accessorFixture = String.raw`interface Cell {
    value?: bigint;
}

export function accessor(
    target: Cell,
    read: (this: Cell) => bigint,
    write: (this: Cell, next: bigint) => void
): boolean {
    return Reflect.defineProperty(target, "value", {
        get: read,
        set: write,
        enumerable: false,
        configurable: true
    });
}
`;
for (const [name, fixture] of [["define", dataFixture], ["defineAccessor", accessorFixture]]) {
  if (readFileSync(new URL("../objects/" + name + ".ts", import.meta.url), "utf8") !== fixture) {
    throw Error("Unexpected defineProperty fixture.");
  }
}

// Include the pinned examples and partial updates in both modes. A field
// present with value undefined is not the same as an omitted field.
const sources = [dataFixture, accessorFixture];
const variants = [
  ["", ""],
  ["", "enumerable: true"],
  ["", "configurable: false, enumerable: false"],
  ["", "value: undefined"],
  ["", "writable: false"],
  ["", "writable: true"],
  ["", "value: -7n, writable: true, configurable: true"],
  ["", "get: undefined"],
  ["", "set: undefined, get: undefined"],
  ["", "get: undefined, value: undefined"],
  [", value: bigint", "value"],
  [", value: bigint", "value, writable: false, enumerable: true, configurable: false"],
  [", value: bigint", "value, writable: true, configurable: false"],
];
const methods = ", read: (this: Cell) => bigint, write: (this: Cell, next: bigint) => void";
for (const fields of [
  "get: read", "set: write", "get: read, set: write", "get: read, set: undefined",
  "get: read, set: write, enumerable: false, configurable: true",
  "set: write, writable: false",
]) variants.push([methods, fields]);
for (const kind of ["Object", "Reflect"]) {
  const result = kind === "Object" ? "Cell" : "boolean";
  for (const [params, fields] of variants) {
    sources.push(`interface Cell { value?: bigint; }
export function define(target: Cell${params}): ${result} {
    return ${kind}.defineProperty(target, "value", { ${fields} });
}
`);
  }
}

function observe(fn, n) {
  const v = n < 192 ? -(2n ** 130n) : 17n;
  const setter = n < 192 ? 3 : 2;
  const sym = Symbol("s");
  const names = ["a", "value", "b", sym, "10"];
  const calls = [];
  const hooks = Array.from({ length: 10 }, (_, i) => function (...args) {
    calls.push(i + "@" + value(this) + "(" + args.map(value).join(",") + ")");
    if (i >= 8) throw BigInt(i);
    return 1000n + BigInt(i);
  });
  const proto = Object.create(null);
  Object.defineProperty(proto, "value", { get: hooks[6], set: hooks[7] });
  const target = Object.create(proto);
  const child = Object.create(target);
  const writable = (n / 12 & 2) === 0;
  const shapes = [
    null, { value: v, writable }, { value: v + 1n, writable }, { value: undefined, writable },
    { get: undefined, set: undefined }, { get: hooks[2], set: hooks[setter] },
    { get: hooks[4], set: hooks[5] }, { get: hooks[2] }, { set: hooks[setter] },
    { get: hooks[4], set: hooks[setter] }, { get: hooks[2], set: hooks[5] },
    { get: hooks[8], set: hooks[9] },
  ];
  for (const prop of ["a", sym]) Object.defineProperty(target, prop, { value: 1n });
  const shape = shapes[n % 12];
  if (shape) Object.defineProperty(target, "value", {
    ...shape, enumerable: (n / 12 & 4) === 0, configurable: (n / 12 & 8) === 0,
  });
  for (const prop of ["b", "10"]) Object.defineProperty(target, prop, { value: 1n });
  if (n / 12 & 1) Object.preventExtensions(target);

  function value(x) {
    if (x === target) return "target";
    if (x === child) return "child";
    if (x === undefined) return "u";
    if (typeof x === "bigint" || typeof x === "boolean") return String(x);
    throw Error("Unexpected return value or receiver.");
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
    const d = Object.getOwnPropertyDescriptor(obj, "value");
    if (!d) return "-";
    const method = f => f === undefined ? "u" : hooks.indexOf(f);
    const kind = "value" in d ? ["d", value(d.value), d.writable] : ["a", method(d.get), method(d.set)];
    return [...kind, d.enumerable, d.configurable].join(":");
  }
  function render() {
    const keys = Reflect.ownKeys(target).map(k => names.indexOf(k)).join("");
    return [descriptor(target), descriptor(child), Object.isExtensible(target),
      keys, Object.getPrototypeOf(target) === proto].join("/");
  }

  const before = render();
  const result = outcome(() => fn.length === 3 ? fn(target, hooks[2], hooks[setter]) : fn(target, v));
  const after = render();
  if (calls.length) throw Error("defineProperty invoked a method.");
  const read = outcome(() => Reflect.get(target, "value", child));
  const write = outcome(() => Reflect.set(target, "value", v - 1n, child));
  return [before, result, after, read, write, render(), "[" + calls.join(",") + "]"].join(" ");
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-define-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = sources.map((source, i) => {
    const stem = join(dir, "define" + i);
    writeFileSync(stem + ".ts", source);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");

  const modeled = runLean("DefineCases.lean", stems);
  const actual = [];
  for (const stem of stems) {
    const mod = await import(pathToFileURL(stem + ".mjs"));
    const fn = mod.define ?? mod.accessor;
    for (let n = 0; n < 384; n++) {
      actual.push([stem, n, observe(fn, n)].join(" "));
    }
  }
  compare(actual, modeled, "compiled Object/Reflect.defineProperty cases");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
