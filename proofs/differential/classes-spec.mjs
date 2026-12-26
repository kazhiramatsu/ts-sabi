import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const program = String.raw`class Base {
    #n = 2n;

    get value(): bigint {
        return this.#n;
    }

    set value(v: bigint) {
        this.#n = v;
    }
}

class Child extends Base {
    #n = 1n;

    get value(): bigint {
        return super.value + this.#n;
    }

    set value(v: bigint) {
        super.value = v - this.#n;
    }
}

export function adjust(delta: bigint): bigint {
    const item = new Child();
    item.value = item.value + delta;
    return item.value;
}
`;
const positive = program + String.raw`
function adjust_ensures(
    delta: bigint,
    result: bigint,
    baseValue: bigint,
    childValue: bigint,
    calls: string
): boolean {
    return result === delta + 3n &&
        baseValue === delta + 2n &&
        childValue === 1n &&
        result === baseValue + childValue &&
        calls === "child.get,base.get,child.set,base.set,child.get,base.get";
}
`;
const negative = program + String.raw`
function adjust_ensures(delta: bigint, result: bigint): boolean {
    return result === delta + 3n && result >= -1000000000000000000000000n;
}
`;
for (const [name, source] of [["classSpec", positive], ["classSpecFault", negative]]) {
  if (readFileSync(new URL("../objects/" + name + ".ts", import.meta.url), "utf8") !== source) {
    throw Error("Unexpected class-spec fixture.");
  }
}

const sources = [[positive, null], [negative, -1000000000000000000000004n]];
const signature = positive.slice(program.length, positive.indexOf("    return result ==="));
for (const [lower, shift] of [[2n ** 100n + 1n, -19n], [-(2n ** 128n + 1n), 37n], [0n, 0n]]) {
  for (const [get, set] of [["+", "-"], ["-", "+"]]) {
    for (const update of ["=", "+", "-"]) {
      const init = get === "+" ? lower + shift : lower - shift;
      const direct = update === "=";
      const body = program.replace("#n = 2n", "#n = " + lower + "n")
        .replace("#n = 1n", "#n = " + shift + "n")
        .replace("super.value +", "super.value " + get)
        .replace("super.value = v -", "super.value = v " + set)
        .replace("item.value + delta", direct ? "delta" : "item.value " + update + " delta");
      const value = direct ? "delta" : init + "n " + update + " delta";
      const base = direct ? "delta " + set + " " + shift + "n" : lower + "n " + update + " delta";
      const calls = (direct ? "" : "child.get,base.get,") + "child.set,base.set,child.get,base.get";
      const claim = "return result === " + value + " && baseValue === " + base +
        " && childValue === " + shift + "n && 2n * result > (" + value + ") * 2n - 1n" +
        " && calls === \"" + calls + "\";\n}\n";
      sources.push([body + signature + claim, null]);
      sources.push([body + signature + claim.replace("baseValue === ", "baseValue === 1n + "), 1n]);
      sources.push([body + signature + claim.replace("child.set,base.set", "base.set,child.set"), 1n]);
    }
  }
}

// Exercise the unchanged compiler output first. The observation copy
// gives each lexical class a private-field reader and wraps its existing
// accessors. Super retains its home object and original receiver.
function instrument(js) {
  return js
    .replace("class Base {", "class Base { static read(obj) { return obj.#n; }")
    .replace("class Child extends Base {", "class Child extends Base { static read(obj) { return obj.#n; }") +
    String.raw`
let receiver;
const trace = [];
for (const [name, cls] of [["base", Base], ["child", Child]]) {
  const proto = cls.prototype;
  const old = Object.getOwnPropertyDescriptor(proto, "value");
  if (old.enumerable || !old.configurable) throw Error("Incorrect accessor attributes.");
  const record = (self, method) => {
    receiver ??= self;
    if (self !== receiver) throw Error("A super access changed the receiver.");
    trace.push(name + "." + method);
  };
  Object.defineProperty(proto, "value", {
    ...old,
    get() { record(this, "get"); return old.get.call(this); },
    set(v) { record(this, "set"); old.set.call(this, v); },
  });
}
export function observe(delta) {
  trace.length = 0;
  receiver = undefined;
  const result = adjust(delta);
  if (Object.getPrototypeOf(receiver) !== Child.prototype ||
      Object.getPrototypeOf(Child.prototype) !== Base.prototype ||
      Object.getPrototypeOf(Child) !== Base || Reflect.ownKeys(receiver).length) {
    throw Error("Incorrect prototype or leaked private field.");
  }
  const base = Base.read(receiver);
  const child = Child.read(receiver);
  const calls = trace.join(",");
  const holds = adjust_ensures(delta, result, base, child, calls);
  if ([result, base, child].some(x => typeof x !== "bigint") || typeof holds !== "boolean") {
    throw Error("Unexpected observation type.");
  }
  return [result, base, child, calls, holds];
}
`;
}

const inputs = [0n, -1n, 1n, -3n, 3n, -77n, 77n, -(2n ** 53n + 1n), 2n ** 53n + 1n,
  -(2n ** 130n), 2n ** 130n, -(2n ** 256n + 1n), 2n ** 256n + 1n,
  -1000000000000000000000003n, -1000000000000000000000004n];
const dir = mkdtempSync(join(tmpdir(), "ts-verify-class-spec-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = sources.map(([ts], i) => {
    const stem = join(dir, "class" + i);
    writeFileSync(stem + ".ts", ts);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("ClassSpecCases.lean", stems);
  const actual = [];
  for (const [i, stem] of stems.entries()) {
    const witness = sources[i][1];
    actual.push([stem, "verify", witness === null, witness ?? "-"].join(" "));
    const { adjust } = await import(pathToFileURL(stem + ".mjs"));
    writeFileSync(stem + "-observed.mjs", instrument(readFileSync(stem + ".mjs", "utf8")));
    const { observe } = await import(pathToFileURL(stem + "-observed.mjs"));
    for (const input of inputs) {
      const value = adjust(input);
      const record = observe(input);
      if (record[0] !== value) throw Error("Instrumentation changed the result.");
      if (witness === input && record.at(-1)) throw Error("Counterexample did not fail.");
      actual.push([stem, input, ...record].join(" "));
    }
  }
  compare(actual, modeled, "compiled class-spec observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
