import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

function source(get, parent, val, same, yes, no, expected = val.replaceAll("v", "x")) {
  const methods = [];
  if (get) {
    const receiver = get === "implicit" ? "" : ", " + get;
    methods.push("get(t, key, receiver) { return Reflect.get(t, key" + receiver + "); }");
  }
  if (parent) methods.push("getPrototypeOf(t) { return " + parent + "; }");
  const body = methods.length ? "{\n        " + methods.join(",\n        ") + "\n    }" : "{}";
  return `interface Outcome {
    value: bigint | undefined;
    target: bigint;
    same: boolean;
    owns: boolean;
}

class Vault {
    #value: bigint;
    constructor(v: bigint) { this.#value = ${val}; }
    get value(): bigint { return this.#value; }
    owns(other: object): boolean { return #value in other; }
}

export function peek(x: bigint, through: boolean): Outcome {
    const target = new Vault(x);
    const proxy = new Proxy(target, ${body});
    let value: bigint | undefined;
    try { value = proxy.value; } catch { value = undefined; }
    return { value, target: target.value, same: proxy instanceof Vault, owns: target.owns(proxy) };
}

function peek_ensures(x: bigint, through: boolean, result: Outcome): boolean {
    return result.target === ${expected} && ${same ? "" : "!"}result.same && !result.owns &&
        (through ? result.value === ${yes ? expected : "undefined"} : result.value === ${no ? expected : "undefined"});
}
`;
}

// Only known fixture text and closed variants are ever executed.
const modules = [];
const choose = "through ? receiver : t";
for (const [name, ts, valid] of [
  ["receiverSpec", source(choose, "", "v + 1n", true, false, true), true],
  ["receiverDefault", source("", "", "v - 4n", true, false, false), true],
  ["receiverHidden", source("implicit", "null", "2n * v + 3n", false, true, true), true],
  ["receiverFault", source("", "", "v + 1n", true, false, true), false],
]) {
  if (readFileSync(new URL("../objects/" + name + ".ts", import.meta.url), "utf8") !== ts) {
    throw Error("Unexpected receiver fixture.");
  }
  modules.push([ts, valid]);
}

for (const [get, yes, no] of [
  ["", false, false], ["implicit", true, true], ["t", true, true], ["receiver", false, false],
  [choose, false, true], ["through ? t : receiver", true, false],
  ["through ? t : t", true, true], ["through ? receiver : receiver", false, false],
]) {
  for (const parent of ["", "null", "Reflect.getPrototypeOf(t)"]) {
    const base = (y, n, expected) =>
      source(get, parent, "3n - 2n * v", parent !== "null", y, n, expected)
        .replace("new Vault(x)", "new Vault(2n * x - 1n)");
    const good = base(yes, no, "5n - 4n * x");
    modules.push([good, true]);
    const wrong = [
      () => base(!yes, no, "5n - 4n * x"),
      () => base(yes, !no, "5n - 4n * x"),
      () => base(yes, no, "5n - 3n * x"),
      () => good.replace("!result.owns", "result.owns"),
    ][Math.floor(modules.length / 2) % 4]();
    modules.push([wrong, false]);
  }
}

// Keep the original module unchanged. A second copy records calls
// and checks that any exception converted to undefined is a TypeError.
function instrument(js) {
  return `export const log = [];
let current;
function record(name) { log.push(name); }
` + js
    .replace("#value;", '#value = record("init");')
    .replace(/this\.#value = [^;]+;/, '$& record("write");')
    .replace(/const target = new Vault\([^;]+;/, '$& current = target;')
    .replace("get value() {", '$& record(this === current ? "target" : "proxy");')
    .replace("owns(other) {", '$& record("owns");')
    .replace("get(t, key, receiver) {", '$& record("get");')
    .replace("getPrototypeOf(t) {", '$& record("parent");')
    .replace("catch {", 'catch (error) { if (!(error instanceof TypeError)) throw error;')
    + "\nexport { peek_ensures as test };\n";
}

function prototype(mode, response) {
  const original = {}, other = {}, target = Object.create(original);
  const result = [null, original, other, undefined, false, target, 42n][response];
  if (mode === 1) Object.preventExtensions(target);
  let calls = 0;
  const { proxy, revoke } = Proxy.revocable(target, {
    getPrototypeOf(t) {
      calls++;
      if (mode === 3 || mode === 4) Object.setPrototypeOf(t, other);
      if (mode === 2 || mode === 4) Object.preventExtensions(t);
      if (mode === 6) throw 7n;
      return result;
    }
  });
  if (mode === 5) revoke();
  function name(o) {
    if (o === original) return "original";
    if (o === other) return "other";
    if (o === target) return "target";
    if (o === null) return "null";
    throw Error("Unexpected prototype.");
  }
  let answer;
  try {
    answer = name(Reflect.getPrototypeOf(proxy));
  } catch (error) {
    if (error === 7n) answer = "thrown";
    else if (error instanceof TypeError) answer = "TypeError";
    else throw error;
  }
  return ["parent", mode, response, answer, name(Reflect.getPrototypeOf(target)),
    Reflect.isExtensible(target), calls].join(" ");
}

const inputs = [-(2n ** 160n), -(2n ** 130n) - 1n, 2n ** 130n + 1n, 2n ** 160n,
  ...Array.from({ length: 33 }, (_, i) => BigInt(i - 16))];
const dir = mkdtempSync(join(tmpdir(), "ts-verify-receivers-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = modules.map(([ts], i) => {
    const stem = join(dir, "receiver" + i);
    writeFileSync(stem + ".ts", ts);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("ReceiverCases.lean", stems);
  const actual = [];
  for (const [i, stem] of stems.entries()) {
    const [, valid] = modules[i];
    actual.push(stem + " verify " + valid);
    const { peek } = await import(pathToFileURL(stem + ".mjs"));
    writeFileSync(stem + "-observed.mjs", instrument(readFileSync(stem + ".mjs", "utf8")));
    const probe = await import(pathToFileURL(stem + "-observed.mjs"));
    let every = true;
    for (const x of inputs) {
      for (const through of [false, true]) {
        probe.log.length = 0;
        const o = peek(x, through);
        const observed = probe.peek(x, through);
        if (Object.keys(o).join(",") !== "value,target,same,owns" ||
            Object.keys(o).some(k => o[k] !== observed[k])) throw Error("Trace altered the result.");
        const holds = probe.test(x, through, o);
        every &&= holds;
        actual.push([stem, x, through, String(o.value), o.target, o.same, o.owns,
          holds, probe.log.join(",")].join(" "));
      }
    }
    if (every !== valid) throw Error("Unexpected receiver contract verdict for " + stem);
  }
  for (let mode = 0; mode < 7; mode++) {
    for (let response = 0; response < 7; response++) actual.push(prototype(mode, response));
  }
  compare(actual, modeled, "proxy receiver observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
