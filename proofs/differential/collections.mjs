import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const fixtures = [
  ["keys", "keys", true, String.raw`interface Bag {
    [key: string | symbol]: bigint;
}

export function keys(obj: Bag): string[] {
    return Object.keys(obj);
}

function keys_ensures(obj: Bag, result: string[]): boolean {
    return Object.keys(obj).length === 0 ? result.length === 0 : result.length > 0;
}
`],
  ["values", "values", true, String.raw`interface Bag {
    [key: string | symbol]: bigint;
}

export function values(obj: Bag): bigint[] {
    return Object.values(obj);
}

function values_ensures(obj: Bag, result: bigint[]): boolean {
    return result.length === Object.keys(obj).length;
}
`],
  ["entries", "entries", true, String.raw`interface Bag {
    [key: string | symbol]: bigint;
}

export function entries(obj: Bag): [string, bigint][] {
    return Object.entries(obj);
}

function entries_ensures(obj: Bag, result: [string, bigint][]): boolean {
    return result.length <= Reflect.ownKeys(obj).length;
}
`],
  ["ownKeys", "ownKeys", true, String.raw`interface Bag {
    [key: string | symbol]: bigint;
}

export function ownKeys(obj: Bag): (string | symbol)[] {
    return Reflect.ownKeys(obj);
}

function ownKeys_ensures(obj: Bag, result: (string | symbol)[]): boolean {
    return result.length >= Object.keys(obj).length;
}
`],
  ["inheritedKeys", "inheritedKeys", true, String.raw`interface Bag {
    [key: string | symbol]: bigint;
}

export function inheritedKeys(obj: Bag): string[] {
    const keys: string[] = [];
    for (const key in obj) {
        keys.push(key);
    }
    return keys;
}

function inheritedKeys_ensures(obj: Bag, result: string[]): boolean {
    return result.length >= Object.keys(obj).length;
}
`],
  ["spread", "copy", true, String.raw`interface Bag {
    [key: string | symbol]: bigint;
}

export function copy(obj: Bag): Bag {
    return { ...obj };
}

function copy_ensures(obj: Bag, result: Bag): boolean {
    return Reflect.ownKeys(result).length >= Object.keys(obj).length;
}
`],
  ["ownKeysFault", "fault", false, String.raw`interface Bag {
    [key: string | symbol]: bigint;
}

export function fault(obj: Bag): (string | symbol)[] {
    return Reflect.ownKeys(obj);
}

function fault_ensures(obj: Bag, result: (string | symbol)[]): boolean {
    return result.length === Object.keys(obj).length;
}
`],
  ["collection", "collect", true, String.raw`interface Bag {
    [key: string | symbol]: bigint;
}

export function collect(obj: Bag): string[] {
    return Object.keys(obj);
}
`],
];
for (const [name, , , source] of fixtures) {
  if (readFileSync(new URL("../objects/" + name + ".ts", import.meta.url), "utf8") !== source) {
    throw Error("Unexpected collection fixture.");
  }
}

// These additional formulas cover all comparisons and a condition
// whose branches disagree when only hidden properties are present.
const variants = [
  ["inheritedKeys", false, "result.length === Object.keys(obj).length"],
  ["entries", false, "result.length === Reflect.ownKeys(obj).length"],
  ["keys", true, "result.length !== 0 ? Object.keys(obj).length > 0 : Object.keys(obj).length === 0"],
  ["ownKeys", false, "Object.keys(obj).length === 0 ? result.length === 0 : result.length > 0"],
  ["values", true, "0 < result.length ? Object.keys(obj).length !== 0 : result.length === 0"],
  ["spread", true, "Reflect.ownKeys(result).length <= Reflect.ownKeys(obj).length"],
  ["spread", false, "Reflect.ownKeys(result).length === Reflect.ownKeys(obj).length"],
];
for (const [id, valid, formula] of variants) {
  const [, name, , source] = fixtures.find(([key]) => key === id);
  fixtures.push([id, name, valid, source.replace(/return [^;]+;\n}\n$/, "return " + formula + ";\n}\n")]);
}

const names = [
  "a", "b", "c", "d", "2", "10", "01", "4294967294", "4294967295", "__proto__",
  "constructor", "", "\uD800", Symbol("a"), Symbol("a"), "new",
];
const keyName = key => String(names.indexOf(key));
const cell = (value, enumerable = true) => ({ value, writable: false, enumerable, configurable: true });

function observe(fn, contract, kind, n) {
  const calls = [];
  const hooks = Array.from({ length: 8 }, (_, id) => function () {
    if (this !== target) throw Error("Wrong getter receiver.");
    calls.push(id + "@target");
    if (id === 2) {
      Reflect.deleteProperty(this, "b");
      Object.defineProperty(this, "c", cell(7n));
      Object.defineProperty(this, "d", cell(8n));
      Object.defineProperty(this, "new", cell(9n));
    }
    if (id === 4 || id === 6) throw BigInt(id);
    return BigInt(1000 + id);
  });
  const getter = (id, enumerable = true) => ({ get: hooks[id], enumerable, configurable: true });

  function descriptor(r, i) {
    if (n === 0) return;
    if (n >= 192 && r === 0) {
      if (i === 0) return getter(2);
      if (i === 1) return getter(4);
      if (i === 2) return cell(0n, false);
      if (i === 13) return getter(n % 2 === 0 ? 7 : 6);
    }
    const code = (n * 7 + i * 11 + r * 13 + Math.floor(n / (i + 1))) % 23;
    if (code % 5 === 0) return;
    if (code === 4) return getter(4, false);
    if (n >= 192 && code === 3) return getter(5);
    const amount = BigInt((n + 1) * (r + 1) * (i + 1)) + (code % 7 === 0 ? 2n ** 130n : 0n);
    return cell(code % 2 === 0 ? -amount : amount, code % 4 !== 0);
  }

  let target = null;
  for (let r = n % 3; r >= 0; r--) {
    // Start from a null prototype before linking each ordinary level.
    // The object-literal symbol ordering probe runs in spread-order.mjs.
    const obj = Object.setPrototypeOf(Object.create(null), target);
    for (let j = 0; j < 15; j++) {
      const i = (j + n + r * 5) % 15;
      const desc = descriptor(r, i);
      if (desc) Object.defineProperty(obj, names[i], desc);
    }
    target = obj;
  }

  function render(result) {
    if (kind === "spread") {
      if (Object.getPrototypeOf(result) !== Object.prototype) throw Error("Unexpected copy prototype.");
      return Reflect.ownKeys(result).map(key => {
        const d = Object.getOwnPropertyDescriptor(result, key);
        if (!d.enumerable || !d.configurable || !d.writable || typeof d.value !== "bigint") {
          throw Error("Copy is missing a writable data property.");
        }
        return keyName(key) + ":" + d.value;
      }).join(",");
    }
    if (!Array.isArray(result)) throw Error("Expected a fresh array.");
    if (kind === "entries") return result.map(([key, v]) => keyName(key) + ":" + v).join(",");
    if (kind === "values") return result.join(",");
    return result.map(keyName).join(",");
  }

  let value;
  try {
    const result = fn(target);
    value = "[" + render(result) + "] " + (!contract || contract(target, result));
  } catch (e) {
    if (typeof e !== "bigint") throw e;
    value = "throw" + e + " -";
  }
  const state = Reflect.ownKeys(target).map(key => {
    const d = Object.getOwnPropertyDescriptor(target, key);
    const attr = "value" in d ? String(d.value) : "g" + hooks.indexOf(d.get);
    return keyName(key) + ":" + (d.enumerable ? "+" : "-") + attr;
  });
  return value + " [" + calls.join(",") + "] [" + state.join(",") + "]";
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-collections-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = fixtures.map(([, , , source], i) => {
    const stem = join(dir, "collect" + i);
    writeFileSync(stem + ".ts", source);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");

  // Lean reads the exact compiler output. An additional copy exposes
  // the pinned private predicate for direct Node evaluation.
  const modeled = runLean("CollectionCases.lean", stems);
  const actual = [];
  for (const [i, stem] of stems.entries()) {
    const [kind, name, valid, source] = fixtures[i];
    const mod = await import(pathToFileURL(stem + ".mjs"));
    let contract;
    if (source.includes("_ensures")) {
      const original = readFileSync(stem + ".mjs", "utf8");
      writeFileSync(stem + "-spec.mjs", original + "\nexport { " + name + "_ensures as test };\n");
      contract = (await import(pathToFileURL(stem + "-spec.mjs"))).test;
    }
    actual.push(stem + " verify " + valid);
    for (let n = 0; n < 384; n++) {
      actual.push([stem, n, observe(mod[name], contract, kind, n)].join(" "));
    }
  }
  compare(actual, modeled, "compiled collection observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
