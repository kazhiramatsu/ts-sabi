import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, join } from "node:path";
import { Script, createContext } from "node:vm";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const fixtures = [
  ["toolkit", `declare var module: { exports: unknown } | undefined;
declare var define: { (deps: [], factory: () => unknown): void; amd: boolean; } | undefined;
declare var Toolkit: {
    fee(x: bigint): bigint;
    total(x: bigint, n: bigint): bigint;
};

(function (factory: () => typeof Toolkit) {
    if (typeof module === "object" && module !== null) {
        module.exports = factory();
    } else if (typeof define === "function" && define.amd) {
        define([], factory);
    } else {
        globalThis.Toolkit = factory();
    }
})(function () {
    function bump(x: bigint): bigint {
        return x + 1n;
    }
    function bump_ensures(x: bigint, result: bigint): boolean {
        return result === 1n + x;
    }
    function fee(x: bigint): bigint {
        return bump(x) + 2n;
    }
    function fee_ensures(x: bigint, result: bigint): boolean {
        return result === x + 3n;
    }
    function total(x: bigint, n: bigint): bigint {
        return n * fee(x);
    }
    function total_ensures(x: bigint, n: bigint, result: bigint): boolean {
        return result === x * n + 3n * n;
    }
    return { total, fee };
});
`, `export as namespace Toolkit;
export function fee(value: bigint): bigint;
export function total(value: bigint, count: bigint): bigint;
`],
  ["equals", `declare var module: { exports: unknown } | undefined;
declare var define: { (deps: [], factory: () => unknown): void; amd: boolean; } | undefined;
declare var Meter: {
    unit(): bigint;
    scale(x: bigint): bigint;
};

(function (factory: () => typeof Meter) {
    if (typeof module === "object" && module !== null) {
        module.exports = factory();
    } else if (typeof define === "function" && define.amd) {
        define([], factory);
    } else {
        globalThis.Meter = factory();
    }
})(function () {
    function unit(): bigint {
        return 2n;
    }
    function unit_ensures(result: bigint): boolean {
        return result === 2n;
    }
    function scale(x: bigint): bigint {
        return unit() * x;
    }
    function scale_ensures(x: bigint, result: bigint): boolean {
        return result === x + x;
    }
    return { unit, scale };
});
`, `export as namespace Meter;
export = Units;
declare namespace Units {
    function scale(value: bigint): bigint;
    function unit(): bigint;
}
`],
  ["fault", `declare var module: { exports: unknown } | undefined;
declare var define: { (deps: [], factory: () => unknown): void; amd: boolean; } | undefined;
declare var Cost: {
    quote(x: bigint): bigint;
    factor(x: bigint): bigint;
};

(function (factory: () => typeof Cost) {
    if (typeof module === "object" && module !== null) {
        module.exports = factory();
    } else if (typeof define === "function" && define.amd) {
        define([], factory);
    } else {
        globalThis.Cost = factory();
    }
})(function () {
    function quote(x: bigint): bigint {
        return factor(x) + 1n;
    }
    function quote_ensures(x: bigint, result: bigint): boolean {
        return result === x + 1n;
    }
    function factor(x: bigint): bigint {
        return 2n * x;
    }
    function factor_ensures(x: bigint, result: bigint): boolean {
        return result === x + x;
    }
    return { quote, factor };
});
`, `export as namespace Cost;
export function quote(value: bigint): bigint;
export function factor(value: bigint): bigint;
`],
];

const modules = ["absent", "null", "object", "other"];
const loaders = ["absent", "other", "unmarked", "amd"];
const inputs = [-(2n ** 170n), -5n, -1n, 0n, 1n, 3n, 17n, 2n ** 170n];

function observe(code, globalName, moduleKind, loaderKind) {
  const priorExport = {}, priorGlobal = {};
  const mod = { exports: priorExport };
  const traces = [];
  let internal, pending;
  const sandbox = {
    [globalName]: priorGlobal,
    __event: value => traces.push(value),
    __capture: methods => { internal = methods; },
  };
  if (moduleKind !== "absent") sandbox.module =
    moduleKind === "object" ? mod : moduleKind === "null" ? null : 0;
  if (loaderKind === "other") sandbox.define = 0;
  if (loaderKind === "amd" || loaderKind === "unmarked") {
    sandbox.define = (dependencies, factory) => {
      if (!Array.isArray(dependencies) || dependencies.length !== 0 ||
          typeof factory !== "function" || pending) throw Error("Unexpected AMD registration");
      pending = factory;
      traces.push("register");
    };
    sandbox.define.amd = loaderKind === "amd";
  }
  const context = createContext(sandbox, { codeGeneration: { strings: false, wasm: false } });
  const prototype = new Script("Object.prototype").runInContext(context);
  code.runInContext(context);
  const common = mod.exports !== priorExport;
  const global = sandbox[globalName] !== priorGlobal;
  if ([common, global, !!pending].filter(Boolean).length !== 1) throw Error("Ambiguous delivery");
  const route = common ? "common" : global ? "global" : "amd";
  const before = traces.join(",");
  const api = common ? mod.exports : global ? sandbox[globalName] : pending();
  if (Object.getPrototypeOf(api) !== prototype) throw Error("Expected ordinary library");
  const keys = Reflect.ownKeys(api).map(key => {
    const d = Object.getOwnPropertyDescriptor(api, key);
    if (!d.enumerable || !d.writable || !d.configurable ||
        typeof d.value !== "function" || d.value.name !== key) throw Error("Unexpected export");
    return key + "/" + d.value.length;
  }).join(",");
  if ((mod.exports !== priorExport) !== common || (sandbox[globalName] !== priorGlobal) !== global) {
    throw Error("Factory changed another destination");
  }
  return { api, route, keys, before, after: traces.join(","), internal };
}

// Keep the original script intact. Instrument a second copy to observe
// the constructor, private helpers, specification functions and writes.
function instrument(code, names, globalName) {
  const all = names.flatMap(name => [name, name + "_ensures"]);
  return code.replace("})(function () {", '})(function () { __event("construct");')
    .replace("return {", "__capture({" + all.join(",") + "}); return {")
    .replace("module.exports = factory();", '$& __event("exports");')
    .replace("globalThis." + globalName + " = factory();", '$& __event("global");');
}

function checkScript(stem, code, actual) {
  const globalName = code.match(/globalThis\.(\w+) = factory\(\);/)[1];
  const names = [...code.matchAll(/function (\w+)\(/g)].map(match => match[1])
    .filter(name => !name.endsWith("_ensures"));
  const original = new Script(code);
  const traced = new Script(instrument(code, names, globalName));
  const lines = [];
  const verdicts = new Map(names.map(name => [name, true]));
  for (const moduleKind of modules) {
    for (const loaderKind of loaders) {
      const ordinary = observe(original, globalName, moduleKind, loaderKind);
      const probe = observe(traced, globalName, moduleKind, loaderKind);
      if (ordinary.route !== probe.route || ordinary.keys !== probe.keys) throw Error("Probe changed API");
      lines.push([stem, moduleKind, loaderKind, ordinary.route, probe.before, probe.after, ordinary.keys].join(" "));
      for (const name of names) {
        const fn = probe.internal[name];
        const exposed = Object.hasOwn(ordinary.api, name);
        if (exposed && fn !== probe.api[name]) throw Error("Wrong exported function");
        for (const x of fn.length ? inputs : [0n]) {
          const args = Array.from({ length: fn.length }, (_, i) => x + BigInt(i) * (x - 1n));
          const result = fn(...args);
          if (typeof result !== "bigint" ||
              (exposed && ordinary.api[name](...args) !== result)) throw Error("Wrong call");
          const holds = probe.internal[name + "_ensures"](...args, result);
          if (!holds) verdicts.set(name, false);
          lines.push([stem, name, exposed, args.join(",") || "_", result, holds].join(" "));
        }
      }
    }
  }
  const flags = names.map(name => name + "=" + verdicts.get(name)).join(",");
  actual.push([stem, globalName, flags].join(" "), ...lines);
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-umd-"));
try {
  const types = join(dir, "empty");
  mkdirSync(types);
  const options = ["--ignoreConfig", "--singleThreaded", "--strict", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "legacy", "--noResolve", "--typeRoots", types];
  const stems = [];
  for (const [name, source, declaration] of fixtures) {
    const stem = join(dir, name);
    for (const [suffix, pinned] of [[".ts", source], [".d.ts", declaration]]) {
      if (readFileSync(new URL("../umd/" + name + suffix, import.meta.url), "utf8") !== pinned) {
        throw Error("Unexpected UMD fixture " + name + suffix);
      }
      writeFileSync(stem + suffix, pinned);
    }
    run(compiler, [...options, "--noEmit", stem + ".d.ts"]);
    run(compiler, [...options, "--noEmitOnError", "--removeComments", "--outDir", dir, stem + ".ts"]);
    stems.push(stem);
  }
  const modeled = runLean("UmdCases.lean", stems);
  const actual = [];
  for (const stem of stems) checkScript(basename(stem), readFileSync(stem + ".js", "utf8"), actual);
  compare(actual, modeled, "UMD observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
