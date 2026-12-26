import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const base = String.raw`const left = Symbol("tag");
const right = Symbol("tag");

class Packet {
    [right] = 2n;
    value = 3n;
    [left] = 4n;
    [2] = 1n;
}

class Sink {
    total = 0n;
    set [left](v: bigint) { this.total = this.total * 10n + v; }
    set [right](v: bigint) { this.total = this.total * 10n + v; }
    set value(v: bigint) { this.total = this.total * 10n + v; }
    set [2](v: bigint) { this.total = this.total * 10n + v; }
}

export function collect(x: bigint): bigint {
    const source = new Packet();
    Object.defineProperty(source, "value", {
        enumerable: true,
        get() {
            source[left] += 1n;
            return x;
        }
    });
    const target = Object.assign(new Sink(), source);
    const copy = { ...source };
    return target.total + (copy[left] ?? 0n) + copy[right];
}

function collect_ensures(
    x: bigint,
    result: bigint,
    total: bigint,
    copiedLeft: bigint | undefined,
    copiedRight: bigint,
    calls: string
): boolean {
`;
const positive = base + String.raw`    return result === 100n * x + 1033n && total === 100n * x + 1025n &&
        copiedLeft === 6n && copiedRight === 2n && calls === "2,get,value,right,left,get";
}
`;
const hide = 'Object.defineProperty(source, left, { enumerable: false });';
const hidden = base.replace("source[left] += 1n;", hide) + String.raw`    return result === 10n * x + 104n && total === 10n * x + 102n &&
        copiedLeft === undefined && copiedRight === 2n && calls === "2,get,value,right,get";
}
`;
const fault = positive.replace("copiedLeft === 6n", "copiedLeft === 5n");
const sources = [];
for (const [name, source, valid] of [
  ["computedSpec", positive, true], ["computedHidden", hidden, true], ["computedFault", fault, false],
]) {
  if (readFileSync(new URL("../objects/" + name + ".ts", import.meta.url), "utf8") !== source) {
    throw Error("Unexpected computed class fixture.");
  }
  sources.push([source, valid]);
}

// Compute coefficients independently from the supplied postconditions.
for (let mask = 0; mask < 16; mask++) {
  const leftFirst = !!(mask & 1), exposed = !!(mask & 2), hiding = !!(mask & 4);
  const factor = mask & 8 ? 13n : 0n;
  const initial = mask & 8 ? -(2n ** 130n) : 4n;
  let body = base.split("function collect_ensures")[0]
    .replace("[right] = 2n;", leftFirst ? `[left] = ${initial}n;` : "[right] = 2n;")
    .replace("[left] = 4n;\n    [2]", (leftFirst ? "[right] = 2n;" : `[left] = ${initial}n;`) + "\n    [2]")
    .replaceAll("* 10n", "* " + factor + "n")
    .replace("enumerable: true", "enumerable: " + exposed)
    .replace("source[left] += 1n;", hiding ? hide : "source[left] += -3n;");
  const first = hiding && exposed ? null : exposed ? initial - 3n : initial;
  const copied = hiding && exposed ? 0n : exposed ? initial - 6n : initial;
  let coeff = 0n, intercept = 1n;
  if (exposed) {
    coeff = 1n;
    intercept *= factor;
  }
  for (const value of (leftFirst ? [first, 2n] : [2n, first])) {
    if (value === null) continue;
    coeff *= factor;
    intercept = intercept * factor + value;
  }
  body += "function collect_ensures(x: bigint, result: bigint): boolean {\n";
  body += `    return result === ${coeff}n * x + ${intercept + copied + 2n}n;\n}\n`;
  sources.push([body, true]);
}

function instrument(js) {
  return "export const log = []; export let state;\n" + js
    .replace(/set (\[left\]|\[right\]|value|\[2\])\(v\) \{/g,
      (text, key) => text + ` if (!(this instanceof Sink)) throw Error("Setter receiver");
        log.push("${key.replace(/[\[\]]/g, "")}");`)
    .replace("get() {", 'get() { if (this !== source) throw Error("Getter receiver"); log.push("get");')
    .replace(/const copy = \{\s*\.\.\.source\s*\};/, "$& state = { source, target, copy, left, right, Sink };")
    + "\nexport { collect_ensures as test };\n";
}

function inspect({ source, target, copy, left, right, Sink }) {
  if (left === right || left.description !== right.description) throw Error("Expected distinct symbols.");
  const names = obj => Reflect.ownKeys(obj).map(k => k === left ? "left" : k === right ? "right" : k).join(",");
  if (names(target) !== "total" || Object.getPrototypeOf(target) !== Sink.prototype ||
      Object.getPrototypeOf(copy) !== Object.prototype) throw Error("Unexpected target shape.");
  for (const k of [left, right, "value", "2"]) {
    const d = Object.getOwnPropertyDescriptor(Sink.prototype, k);
    if (d.enumerable || !d.configurable || d.get || typeof d.set !== "function") throw Error("Missing setter.");
  }
  for (const obj of [target, copy]) {
    for (const k of Reflect.ownKeys(obj)) {
      const d = Object.getOwnPropertyDescriptor(obj, k);
      if (typeof d.value !== "bigint" || !d.enumerable || !d.writable || !d.configurable) {
        throw Error("Expected an ordinary copied data property.");
      }
    }
  }
  const a = Object.getOwnPropertyDescriptor(source, left);
  const b = Object.getOwnPropertyDescriptor(source, "value");
  if (!a.configurable || !a.writable || typeof a.value !== "bigint" ||
      !b.configurable || b.set || typeof b.get !== "function") throw Error("Unexpected source descriptor.");
  return {
    values: [target.total, copy[left], copy[right]],
    details: [names(source), a.value, a.enumerable, b.enumerable, names(copy), copy[2], copy.value],
  };
}

const inputs = [-(2n ** 160n), -(2n ** 130n) - 1n, 2n ** 130n + 1n, 2n ** 160n,
  ...Array.from({ length: 129 }, (_, i) => BigInt(i - 64))];
const dir = mkdtempSync(join(tmpdir(), "ts-verify-computed-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = sources.map(([ts], i) => {
    const stem = join(dir, "computed" + i);
    writeFileSync(stem + ".ts", ts);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("ComputedCases.lean", stems);
  const actual = [];
  for (const [i, stem] of stems.entries()) {
    const [, valid] = sources[i];
    actual.push(stem + " verify " + valid);
    const mod = await import(pathToFileURL(stem + ".mjs"));
    writeFileSync(stem + "-observed.mjs", instrument(readFileSync(stem + ".mjs", "utf8")));
    const probe = await import(pathToFileURL(stem + "-observed.mjs"));
    let every = true;
    for (const x of inputs) {
      probe.log.length = 0;
      const result = mod.collect(x);
      if (result !== probe.collect(x)) throw Error("Observation changed the result.");
      const { values, details } = inspect(probe.state);
      const calls = probe.log.join(",");
      const holds = probe.test(x, result, ...values, calls);
      every &&= holds;
      actual.push([stem, x, result, ...values, calls, ...details, holds].map(String).join(" "));
    }
    if (every !== valid) throw Error("Unexpected contract verdict for " + stem);
  }
  compare(actual, modeled, "compiled computed-key observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
