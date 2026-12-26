import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const fixtures = [
  ["fluentSpec", `class Counter {
    ;
    #n = 1n;
    ;
    add(v: bigint): this {
        this.#n += v;
        return this;
    }
    ;
    get value(): bigint {
        return this.#n;
    }
    ;
}

class Repeater extends Counter {
    ;
    twice(v: bigint): this {
        return this.add(v).add(v);
    }
    ;
}

export function tally(x: bigint): bigint {
    const item = new Repeater();
    const result = item.add(x).twice(item.value + 1n).add(3n);
    return result === item ? result.value : 0n;
}

function tally_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 8n;
}
`, true],
  ["fluentDirect", `class Count {
    #n: bigint = -1n;

    add(delta: bigint): this {
        this.#n += delta;
        return this;
    }

    get value(): bigint {
        return this.#n;
    }
}

class Derived extends Count {
    twice(amount: bigint): this {
        return this.add(amount).add(amount);
    }
}

export function twiceCurrent(x: bigint): bigint {
    const item = new Derived();
    return item.add(x).twice(2n * x).add(item.value).value;
}

function twiceCurrent_ensures(x: bigint, result: bigint): boolean {
    return result === 10n * x - 2n;
}
`, true],
  ["fluentFault", `class Counter {
    #n = 0n;
    add(v: bigint): this {
        this.#n += v;
        return this;
    }
    get value(): bigint {
        return this.#n;
    }
}

class Repeater extends Counter {
    twice(v: bigint): this {
        return this.add(v).add(v);
    }
}

export function once(x: bigint): bigint {
    const item = new Repeater();
    const last = item.add(x).twice(item.value);
    return last.value;
}

function once_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x;
}
`, false],
];
const modules = [];
for (const [name, source] of fixtures) {
  if (readFileSync(new URL("../objects/" + name + ".ts", import.meta.url), "utf8") !== source) {
    throw Error("Unexpected fluent fixture " + name);
  }
  modules.push(source);
}

// Only the pinned modules and these fixed variants are ever executed.
for (const initial of ["-2n", "0n", (2n ** 100n + 1n) + "n"]) {
  for (const chain of [
    "item", "item.add(x)", "item.twice(x)", "item.add(x).twice(item.value)",
    "item.twice(x).add(item.value - x)", "item.twice(item.value + item.value)",
    "item.add(1n).add(2n * x).twice(item.value).add(-1n)",
    "item.twice(x).twice(item.value).twice(2n * item.value - x)",
  ]) {
    modules.push(fixtures[0][1].replace("#n = 1n", "#n = " + initial)
      .replace("item.add(x).twice(item.value + 1n).add(3n)", chain));
  }
}

// Instrument a separate copy. The private initializer records only
// receiver identity. Each getter and each private write is observed.
function instrument(code, name) {
  const child = code.match(/class (\w+) extends (\w+)/);
  const owner = child[2];
  const derived = child[1];
  const prefix = `let __self, __events;
function __log(self, entry) {
  if (self !== __self || Object.getPrototypeOf(self) !== ${derived}.prototype ||
      Object.getPrototypeOf(${derived}.prototype) !== ${owner}.prototype) {
    throw Error("Method returned a different receiver");
  }
  __events.push(entry);
}
`;
  const changed = code
    .replace(/#n = ([^;]+);/, '#n = (__self = this, __events.push("init"), $1);')
    .replace(/(add|twice)\((\w+)\) \{/g, '$1($2) { __log(this, "$1(" + $2 + ")");')
    .replace("get value() {", 'get value() { __log(this, "get");')
    .replace(/(this\.#n \+= \w+;)/, '$1 __log(this, "set(" + this.#n + ")");');
  return prefix + changed + `
export function observe(x) {
  __events = [];
  const result = ${name}(x);
  return [result, ${name}_ensures(x, result), __events.join("|")];
}
`;
}

const inputs = [-(2n ** 180n), -11n, -1n, 0n, 1n, 4n, 9n, 2n ** 180n];
const dir = mkdtempSync(join(tmpdir(), "ts-verify-fluent-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = modules.map((source, i) => {
    const stem = join(dir, "fluent" + i);
    writeFileSync(stem + ".ts", source);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("FluentCases.lean", stems);
  const actual = [];
  for (const [i, stem] of stems.entries()) {
    const code = readFileSync(stem + ".mjs", "utf8");
    const name = code.match(/export function (\w+)/)[1];
    const original = await import(pathToFileURL(stem + ".mjs"));
    writeFileSync(stem + "-observed.mjs", instrument(code, name));
    const probe = await import(pathToFileURL(stem + "-observed.mjs"));
    const lines = [];
    let every = true;
    for (const x of inputs) {
      const result = original[name](x);
      const [value, holds, log] = probe.observe(x);
      if (result !== value) throw Error("Probe changed result");
      every &&= holds;
      lines.push([stem, x, result, holds, log].join(" "));
    }
    if (i < fixtures.length && fixtures[i][2] !== every) throw Error("Unexpected fluent verdict.");
    actual.push(stem + " verify " + every, ...lines);
  }
  const first = stems[0];
  const code = readFileSync(first + ".mjs", "utf8");
  writeFileSync(first + "-brand.mjs", code + "\nexport { Counter, Repeater };");
  const { Counter, Repeater } = await import(pathToFileURL(first + "-brand.mjs"));
  try {
    Counter.prototype.add.call(Object.create(Repeater.prototype), 1n);
    throw Error("Missing private field accepted");
  } catch (error) {
    if (!(error instanceof TypeError)) throw error;
    actual.push("unbranded TypeError");
  }
  compare(actual, modeled, "fluent class observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
