import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Construct all modules from a fixed template. The named fixtures must
// match exactly, and no text from outside this set is ever evaluated.
function source(route, report, transform, assigned, accepted, threw, actual) {
  const receiver = route === "implicit" ? "" : ", " + route;
  const set = "Reflect.set(t, key, v" + receiver + ");";
  const body = report === null ? "return " + set : set + "\n            return " + report + ";";
  const trap = route === null ? "{}" : `{
        set(t, key, v, receiver) {
            ${body}
        }
    }`;
  return `interface Outcome {
    assigned: bigint | undefined;
    accepted: boolean | undefined;
    threw: boolean;
    value: bigint;
    attempts: bigint;
}

export function write(x: bigint, through: boolean, strict: boolean): Outcome {
    const audit = { value: 0n };
    class Vault {
        #value: bigint;
        constructor(v: bigint) { this.#value = v + 1n; }
        get value(): bigint { return this.#value; }
        set value(v: bigint) {
            audit.value += 1n;
            this.#value = ${transform};
        }
    }
    const target = new Vault(x);
    const proxy = new Proxy(target, ${trap});
    const next = x + 2n;
    let assigned: bigint | undefined;
    let accepted: boolean | undefined;
    let threw = false;
    try {
        if (strict) { assigned = proxy.value = next; }
        else { accepted = Reflect.set(proxy, "value", next); }
    } catch { threw = true; }
    return { assigned, accepted, threw, value: target.value, attempts: audit.value };
}

function write_ensures(x: bigint, through: boolean, strict: boolean, result: Outcome): boolean {
    return result.assigned === ${assigned} &&
        result.accepted === ${accepted} &&
        result.threw === ${threw} &&
        result.value === ${actual} &&
        result.attempts === 1n;
}
`;
}

const normal = "through ? receiver : t";
const failure = "(through || strict)";
const status = value => "(through || strict ? undefined : " + value + ")";
const modules = [];
for (const [name, ts, valid] of [
  ["setterSpec", source(normal, null, "v + 3n", "(!through && strict ? x + 2n : undefined)",
    status(true), "through", "(through ? x + 1n : x + 5n)"), true],
  ["setterFalse", source(normal, false, "v", "undefined", status(false), failure,
    "(through ? x + 1n : x + 2n)"), true],
  ["setterDefault", source(null, null, "v", "undefined", "undefined", "true", "x + 1n"), true],
  ["setterFault", source(normal, false, "v", "undefined", status(false), failure, "x + 1n"), false],
]) {
  if (readFileSync(new URL("../objects/" + name + ".ts", import.meta.url), "utf8") !== ts) {
    throw Error("Unexpected setter fixture.");
  }
  modules.push([ts, valid]);
}

// Vary receiver forwarding independently of the trap's response. The
// assignment expression returns the RHS, even if the setter transforms it.
for (const [route, forward] of [
  [null, "true"], ["implicit", "false"], ["t", "false"], ["receiver", "true"],
  [normal, "through"], ["through ? t : receiver", "!through"],
  ["through ? t : t", "false"], ["through ? receiver : receiver", "true"],
]) {
  for (const report of route === null ? [null] : [null, true, false]) {
    const yes = report !== false;
    const assigned = yes ? "(!" + forward + " && strict ? 2n * x - 1n : undefined)" : "undefined";
    const accepted = "(" + forward + " || strict ? undefined : " + yes + ")";
    const threw = yes ? forward : "(" + forward + " || strict)";
    const actual = "(" + forward + " ? 2n - 2n * x : 4n * x)";
    const ts = source(route, report, "2n * v + 2n", assigned, accepted, threw, actual)
      .replace("value: 0n", "value: x + 1n")
      .replace("this.#value = v + 1n", "this.#value = 3n - v")
      .replace("audit.value += 1n", "audit.value += 2n")
      .replace("new Vault(x)", "new Vault(2n * x + 1n)")
      .replace("next = x + 2n", "next = 2n * x - 1n")
      .replace("attempts === 1n", "attempts === x + 3n");
    modules.push([ts, true]);
    modules.push([ts.replace("attempts === x", "attempts === x + x"), false]);
  }
}

// Compare an instrumented copy with the unmodified result. The second
// write marker is reached only when the private assignment completes.
function instrument(js) {
  return `export const log = [];
let current;
function record(value) { log.push(value); }
` + js
    .replace("#value;", '#value = record("init");')
    .replace(/this\.#value = [^;]+;/g, '$& record("write");')
    .replace(/const target = new Vault\([^;]+;/, '$& current = target;')
    .replace("get value() {", '$& record("read");')
    .replace("set value(v) {", '$& record(this === current ? "target" : "proxy");')
    .replace(/audit\.value \+= [^;]+;/, '$& record("audit");')
    .replace("set(t, key, v, receiver) {", '$& record("trap");')
    .replace("catch {", 'catch (error) { if (!(error instanceof TypeError)) throw error;')
    + "\nexport { write_ensures as test };\n";
}

function generic(mode, answer, strict) {
  const target = {};
  const descriptor = [null, { value: 1n }, { value: 2n }, { get() { return 1n; } },
    { set(_) {} }, { value: 1n, configurable: true }, { value: 1n, writable: true }][mode];
  let calls = 0;
  const proxy = new Proxy(target, {
    set(t, key, value, receiver) {
      calls++;
      if (t !== target || key !== "value" || value !== 2n || receiver !== proxy) {
        throw Error("Unexpected set trap arguments.");
      }
      if (descriptor) Object.defineProperty(t, key, descriptor);
      if (answer === 6) throw 7n;
      return [false, true, 0n, 1n, undefined, {}][answer];
    }
  });
  let result;
  try {
    result = strict ? (proxy.value = 2n) : Reflect.set(proxy, "value", 2n);
  } catch (error) {
    if (error === 7n) result = "thrown";
    else if (error instanceof TypeError) result = "TypeError";
    else throw error;
  }
  const d = Object.getOwnPropertyDescriptor(target, "value");
  const state = !d ? "absent" : d.get ? "getter" : d.set ? "setter"
    : [d.value, d.writable, d.configurable].join("/");
  return ["trap", mode, answer, strict, result, state, calls].join(" ");
}

const inputs = [-(2n ** 160n), -(2n ** 130n) - 1n, 2n ** 130n + 1n, 2n ** 160n,
  ...Array.from({ length: 17 }, (_, i) => BigInt(i - 8))];
const dir = mkdtempSync(join(tmpdir(), "ts-verify-setters-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = modules.map(([ts], i) => {
    const stem = join(dir, "setter" + i);
    writeFileSync(stem + ".ts", ts);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("SetterCases.lean", stems);
  const actual = [];
  for (const [i, stem] of stems.entries()) {
    const [, valid] = modules[i];
    actual.push(stem + " verify " + valid);
    const { write } = await import(pathToFileURL(stem + ".mjs"));
    writeFileSync(stem + "-observed.mjs", instrument(readFileSync(stem + ".mjs", "utf8")));
    const probe = await import(pathToFileURL(stem + "-observed.mjs"));
    let every = true;
    for (const x of inputs) {
      for (const through of [false, true]) {
        for (const strict of [false, true]) {
          probe.log.length = 0;
          const o = write(x, through, strict);
          const observed = probe.write(x, through, strict);
          if (Object.keys(o).join(",") !== "assigned,accepted,threw,value,attempts" ||
              Object.keys(o).some(k => o[k] !== observed[k])) throw Error("Trace altered the result.");
          const validCall = probe.test(x, through, strict, o);
          every &&= validCall;
          actual.push([stem, x, through, strict, String(o.assigned), String(o.accepted),
            o.threw, o.value, o.attempts, validCall, probe.log.join(",")].join(" "));
        }
      }
    }
    if (every !== valid) throw Error("Unexpected setter contract verdict for " + stem);
  }
  for (let mode = 0; mode < 7; mode++) {
    for (let answer = 0; answer < 7; answer++) {
      for (const strict of [false, true]) actual.push(generic(mode, answer, strict));
    }
  }
  compare(actual, modeled, "proxy setter observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
