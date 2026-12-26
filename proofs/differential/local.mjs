import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const fixtures = {
  localLiteral: String.raw`export function triple(x: bigint): bigint {
    const box = { value: 3n * x - 2n };
    return box.value;
}
function triple_ensures(x: bigint, result: bigint): boolean {
    return result === x + x + x - 2n && result < 3n * x;
}
`,
  localAssign: String.raw`export function copy(x: bigint): bigint {
    return Object.assign({}, { value: 2n * x + 1n }).value;
}
function copy_ensures(x: bigint, result: bigint): boolean {
    return result === x + x + 1n;
}
`,
  localPrototype: String.raw`export function lookup(x: bigint): bigint {
    return Object.setPrototypeOf({}, { value: 5n - x }).value;
}
function lookup_ensures(x: bigint, result: bigint): boolean {
    return result + x === 5n;
}
`,
  localProxy: String.raw`export function project(x: bigint): bigint {
    return new Proxy({ value: x + 1n }, { get: (t) => 2n * t.value - x }).value;
}
function project_ensures(x: bigint, result: bigint): boolean {
    return result === x + 2n && result > x;
}
`,
  localAccessor: String.raw`class Box {
    #x: bigint = -3n;
    get value(): bigint {
        return this.#x;
    }
    set value(v: bigint) {
        this.#x = v * 3n - 2n;
    }
}

export function adjust(x: bigint): bigint {
    const box = new Box();
    box.value = x + 1n;
    return box.value;
}
function adjust_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 1n;
}
`,
  localInheritance: String.raw`class Base {
    value(a: bigint): bigint {
        return 2n * a;
    }
}
class Derived extends Base {
    #delta = 3n;
    override value(v: bigint): bigint {
        return super.value(v) - this.#delta;
    }
}

export function score(x: bigint): bigint {
    return new Derived().value(x + 2n);
}
function score_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x + 1n;
}
`,
  localConstant: String.raw`class Base {
    value(): bigint {
        return 5n;
    }
}
class Derived extends Base {
    #delta = -2n;
    override value(): bigint {
        return super.value() + this.#delta;
    }
}

export function read(): bigint {
    return new Derived().value();
}
function read_ensures(result: bigint): boolean {
    return result === 3n;
}
`,
  localFault: String.raw`export function increase(x: bigint): bigint {
    return new Proxy({ value: x }, { get: (t) => t.value + 1n }).value;
}
function increase_ensures(x: bigint, result: bigint): boolean {
    return result <= 12n;
}
`,
};
const sources = [];
for (const [name, source] of Object.entries(fixtures)) {
  if (readFileSync(new URL("../objects/" + name + ".ts", import.meta.url), "utf8") !== source) {
    throw Error("Unexpected local object fixture.");
  }
  sources.push([source, name !== "localFault"]);
}

const { localLiteral, localAssign, localPrototype, localProxy, localAccessor,
  localInheritance, localConstant } = fixtures;
const literal = "const box = { value: 3n * x - 2n };\n    return box.value;";
sources.push([localLiteral.replace(literal, "return { value: 3n * x - 2n }.value;"), true]);
sources.push([localLiteral.replace(literal, "return ({ value: 3n * x - 2n }).value;"), true]);
sources.push([localLiteral.replace("result < 3n * x", "result >= 3n * x"), false]);
sources.push([localAssign.replace("assign({}", "assign({ value: -x }"), true]);
const prototype = "return Object.setPrototypeOf({}, { value: 5n - x }).value;";
for (const candidate of ["null", "{ value: x }"]) {
  sources.push([localPrototype.replace(prototype, `const o = { value: 5n - x };
    Object.setPrototypeOf(o, ${candidate});
    return o.value;`), true]);
  sources.push([localPrototype.replace(prototype,
    `return Object.setPrototypeOf({ value: 5n - x }, ${candidate}).value;`), true]);
}
sources.push([localProxy.replace("(t) => 2n * t.value - x", "t => t.value + 1n"), true]);
sources.push([localProxy.replace("(t) => 2n * t.value - x", "t => t.value + t.value - x"), true]);
sources.push([localProxy.replace("2n * t.value", "3n * t.value"), false]);
sources.push([localAccessor.replace("v * 3n", "v * -3n").replace("3n * x + 1n", "-3n * x - 5n"), true]);
sources.push([localAccessor.replace("x + 1n;", "x + 2n;"), false]);
sources.push([localInheritance.replace("- this.#delta", "+ this.#delta").replace("2n * x + 1n", "2n * x + 7n"), true]);
sources.push([localInheritance.replace("x + 2n", "x - 2n"), false]);
sources.push([localConstant.replace("result === 3n", "result === 4n"), false]);

// Use a separate copy for the trace. The unchanged module supplies the
// public result. Only these fixed, generated sources can be executed.
const hooks = String.raw`export const log = [];
const Object = {
  assign(dst, src) {
    const value = globalThis.Object.assign(dst, src);
    if (value !== dst || value.value !== src.value) throw Error("Assign mismatch.");
    log.push("assign");
    return value;
  },
  setPrototypeOf(dst, parent) {
    const value = globalThis.Object.setPrototypeOf(dst, parent);
    if (value !== dst || Reflect.getPrototypeOf(dst) !== parent) throw Error("Parent mismatch.");
    log.push(parent === null ? "null" : "parent");
    return value;
  }
};
class Proxy {
  constructor(target, handler) {
    const trap = handler.get;
    handler.get = function (...args) {
      log.push("trap");
      return Reflect.apply(trap, this, args);
    };
    return new globalThis.Proxy(target, handler);
  }
}
`;
function observed(js, name) {
  const methods = ["base", "derived"];
  return hooks + js
    .replace("get value() {", 'get value() { log.push("get");')
    .replace("set value(v) {", 'set value(v) { log.push("set");')
    .replace(/^( +value\(\w*\) \{)/gm, code => code + ' log.push("' + methods.shift() + '");')
    + "\nexport { " + name + "_ensures as test };\n";
}

const inputs = [-(2n ** 160n), -(2n ** 130n) - 3n, 2n ** 130n + 3n, 2n ** 160n,
  ...Array.from({ length: 321 }, (_, i) => BigInt(i - 160))];
const dir = mkdtempSync(join(tmpdir(), "ts-verify-local-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = sources.map(([ts], i) => {
    const stem = join(dir, "local" + i);
    writeFileSync(stem + ".ts", ts);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("LocalCases.lean", stems);
  const actual = [];
  for (const [i, stem] of stems.entries()) {
    const [, valid] = sources[i];
    actual.push(stem + " verify " + valid);
    const mod = await import(pathToFileURL(stem + ".mjs"));
    const [name] = Object.keys(mod);
    if (Object.keys(mod).length !== 1) throw Error("Unexpected exports.");
    writeFileSync(stem + "-observed.mjs", observed(readFileSync(stem + ".mjs", "utf8"), name));
    const probe = await import(pathToFileURL(stem + "-observed.mjs"));
    let every = true;
    for (const x of (mod[name].length ? inputs : [0n])) {
      const args = mod[name].length ? [x] : [];
      probe.log.length = 0;
      const result = mod[name](...args);
      if (result !== probe[name](...args)) throw Error("Observation changed the result.");
      const holds = probe.test(...args, result);
      every &&= holds;
      actual.push([stem, x, result, holds, "[" + probe.log.join(",") + "]"].join(" "));
    }
    if (every !== valid) throw Error("Unexpected contract verdict for " + stem);
  }
  compare(actual, modeled, "compiled local object observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
