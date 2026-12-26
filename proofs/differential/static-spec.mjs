import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const base = String.raw`class Base {
    static #n: bigint = 2n;
    static {
        this.#n += 3n;
    }
    static get value(): bigint {
        return Base.#n;
    }
    static has(item: object): boolean {
        return #n in item;
    }
}

class Counter extends Base {
    static #n: bigint = 4n;
    static {
        this.#n += super.value;
    }
    static step(delta: bigint): bigint {
        if (super.has(this) || !(#n in this)) {
            return 0n;
        }
        this.#n += delta;
        return this.#n + super.value;
    }
}

export function tick(delta: bigint): bigint {
    return Counter.step(delta);
}

function tick_ensures(
    initial: bigint,
    base: bigint,
    before: bigint,
    delta: bigint,
    after: bigint,
    result: bigint,
    baseBrand: boolean,
    ownBrand: boolean
): boolean {
    return initial === 9n && base === 5n && !baseBrand && ownBrand &&
`;
const positive = base + String.raw`        after === before + delta && result === after + base;
}
`;
const negative = base + String.raw`        after === initial + delta && result === after + base;
}
`;
for (const [name, source] of [["staticSpec", positive], ["staticSpecFault", negative]]) {
  if (readFileSync(new URL("../objects/" + name + ".ts", import.meta.url), "utf8") !== source) {
    throw Error("Unexpected static-spec fixture.");
  }
}

const sources = [[positive, true], [negative, false]];
for (const [a, shift, b] of [[2n, 3n, 4n], [-9n, 0n, 0n], [2n ** 130n, -19n, -(2n ** 160n)]]) {
  for (let mask = 0; mask < 16; mask++) {
    const [baseOp, initOp, update, combine] = [1, 2, 4, 8].map(bit => mask & bit ? "-" : "+");
    const baseValue = baseOp === "+" ? a + shift : a - shift;
    const initial = initOp === "+" ? b + baseValue : b - baseValue;
    const ts = positive.replace("bigint = 2n", "bigint = " + a + "n")
      .replace("bigint = 4n", "bigint = " + b + "n")
      .replace("+= 3n", baseOp + "= " + shift + "n")
      .replace("+= super.value", initOp + "= super.value")
      .replace("+= delta", update + "= delta")
      .replace("+ super.value", combine + " super.value")
      .replace("9n && base === 5n", initial + "n && base === " + baseValue + "n")
      .replace("before + delta", "before " + update + " delta")
      .replace("after + base", "after " + combine + " base");
    if (ts !== positive) sources.push([ts, true]);
  }
}

function input(n, last) {
  const v = BigInt(n);
  return [1n, 0n, 2n ** 145n + v, -last, -(2n ** 130n) - v, last - v, -1n, 2n * last + 3n][n % 8];
}

function observed(js) {
  return "export const log = [];\n" + js
    .replace("class Counter extends Base {", `class Counter extends Base {
    static view() { return Counter.#n; }
    static owns(obj) { return #n in obj; }`)
    .replace("static get value() {", 'static get value() { log.push("get");')
    .replace("static has(item) {", 'static has(item) { log.push("has");')
    .replace("static step(delta) {", 'static step(delta) { log.push("step");')
    + "\nexport { Base, Counter, tick_ensures as test };\n";
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-static-spec-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = sources.map(([ts], i) => {
    const stem = join(dir, "static" + i);
    writeFileSync(stem + ".ts", ts);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("StaticSpecCases.lean", stems);
  const actual = [];
  for (const [i, stem] of stems.entries()) {
    const [, valid] = sources[i];
    actual.push(stem + " verify " + valid);
    const mod = await import(pathToFileURL(stem + ".mjs"));
    if (Object.keys(mod).join() !== "tick") throw Error("A private class escaped the module.");
    writeFileSync(stem + "-observed.mjs", observed(readFileSync(stem + ".mjs", "utf8")));
    const probe = await import(pathToFileURL(stem + "-observed.mjs"));
    const { Base, Counter, log } = probe;
    const initial = Counter.view(), initCalls = log.join(",");
    actual.push([stem, "init", initial, Base.value, initCalls].join(" "));
    if (Counter.owns(Base) || !Base.has(Base)) throw Error("Unexpected base brands.");
    let last = 0n, every = true;
    for (let n = 0; n < 128; n++) {
      const before = Counter.view(), delta = input(n, last);
      const baseBrand = Base.has(Counter), ownBrand = Counter.owns(Counter);
      log.length = 0;
      const result = mod.tick(delta), observedResult = probe.tick(delta);
      if (result !== observedResult) throw Error("Observation changed the return value.");
      const calls = log.join(","), after = Counter.view(), base = Base.value;
      const holds = probe.test(initial, base, before, delta, after, result, baseBrand, ownBrand);
      every &&= holds;
      actual.push([stem, n, before, delta, after, result, base, baseBrand, ownBrand, holds, calls].join(" "));
      last = result;
    }
    if (every !== valid) throw Error("Unexpected contract verdict for " + stem);
    for (const receiver of [Base, Counter.prototype, undefined]) {
      const before = Counter.view();
      log.length = 0;
      let result;
      try {
        result = Counter.step.call(receiver, 100n);
      } catch (e) {
        if (!(e instanceof TypeError)) throw e;
        result = "TypeError";
      }
      if (before !== Counter.view()) throw Error("Borrowed method mutated state.");
      actual.push([stem, "borrowed", result, log.join(",")].join(" "));
    }
  }
  compare(actual, modeled, "compiled static-spec observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
