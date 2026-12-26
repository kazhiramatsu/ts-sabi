import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const lower = String.raw`class Base {
    #x: bigint = 0n;
    constructor(public readonly seed: bigint) {
        this.#x = this.seed + 1n;
`;
const upper = String.raw`    }
    value(): bigint {
        return this.#x;
    }
}

class Counter extends Base {
    #delta: bigint = super.value();
    constructor(seed: bigint, public readonly step: bigint) {
        super(seed);
        this.#delta += this.step;
    }
    override value(): bigint {
        return super.value() + this.#delta;
    }
}

export function score(x: bigint): bigint {
    return new Counter(x, 2n).value();
}
`;
const total = String.raw`function score_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x + 4n;
}
`;
const header = String.raw`function score_ensures(
    x: bigint,
    result: bigint | undefined,
    threw: boolean,
    seed: bigint,
    base: bigint,
    step: bigint | undefined,
    delta: bigint | undefined
): boolean {
`;
const failure = header + String.raw`    return threw && result === undefined && seed === x && base === x + 1n &&
        step === undefined && delta === undefined;
}
`;
const normal = lower + upper;
const early = lower + "        this.value();\n" + upper;
const sources = [];
for (const [name, source, valid] of [
  ["constructorSpec", normal + total, true],
  ["constructorEarly", early + failure, true],
  ["constructorFault", early + total, false],
]) {
  if (readFileSync(new URL("../objects/" + name + ".ts", import.meta.url), "utf8") !== source) {
    throw Error("Unexpected constructor fixture.");
  }
  sources.push([source, valid]);
}

for (let mask = 0; mask < 16; mask++) {
  const [offset, update, combine] = [1, 2, 4].map(bit => mask & bit ? "-" : "+");
  const stops = !!(mask & 8);
  const modifier = ["public", "private", "protected", "readonly"][mask % 4];
  const code = (stops ? early : normal)
    .replaceAll("public readonly", modifier)
    .replace("this.seed + 1n", "this.seed " + offset + " 1n")
    .replace("super(seed)", "super(2n * seed + 1n)")
    .replace("+= this.step", update + "= this.step")
    .replace("+ this.#delta", combine + " this.#delta")
    .replace("new Counter(x, 2n)", "new Counter(x + 2n, x - 3n)");
  const seed = "(2n * (x + 2n) + 1n)", step = "(x - 3n)";
  const base = `(${seed} ${offset} 1n)`;
  const delta = `(${base} ${update} ${step})`;
  const result = `(${base} ${combine} ${delta})`;
  const state = `seed === ${seed} && base === ${base}`;
  const spec = stops
    ? `threw && result === undefined && ${state} && step === undefined && delta === undefined`
    : `!threw && result === ${result} && ${state} && step === ${step} && delta === ${delta}`;
  const source = code + header + "    return " + spec + ";\n}\n";
  sources.push([source, true]);
  sources.push([source.replace(state, `seed === ${seed} && base === ${base} + 1n`), false]);
}

// Pair the original module with a trace-only copy. The trace captures
// the throwing constructor's partial state without changing its return.
function instrument(js) {
  const prelude = String.raw`export const log = [];
let instance;
function mark(label, value) { log.push(label); return value; }
export function inspect() {
  return [instance.seed, Base.slot(instance), instance.step, Counter.slot(instance)];
}
`;
  const methods = ["base.call", "child.call"];
  return prelude + js
    .replace("class Base {", "class Base { static slot(o) { return o.#x; }")
    .replace("class Counter extends Base {",
      "class Counter extends Base { static slot(o) { return #delta in o ? o.#delta : undefined; }")
    .replace("    seed;", '    seed = mark("seed.init", undefined);')
    .replace("    step;", '    step = mark("step.init", undefined);')
    .replace("#x = 0n;", '#x = mark("base.init", 0n);')
    .replace("#delta = super.value();", '#delta = mark("delta.init", super.value());')
    .replace("this.seed = seed;", `instance = this;
        if (!Object.hasOwn(this, "seed") || this.seed !== undefined || !(#x in this))
            throw Error("Wrong base initialization phase.");
        this.seed = seed; log.push("seed.write");`)
    .replace("this.step = step;", `if (!Object.hasOwn(this, "step") || this.step !== undefined || !(#delta in this))
            throw Error("Wrong derived initialization phase.");
        this.step = step; log.push("step.write");`)
    .replace(/this\.#x = this\.seed [+-] 1n;/, '$& log.push("base.write");')
    .replace(/this\.#delta [+-]= this\.step;/, '$& log.push("delta.write");')
    .replace(/^    value\(\) \{/gm, line => line + ' log.push("' + methods.shift() + '");')
    + "\nexport { score_ensures as test };\n";
}

function call(mod, x) {
  try {
    const value = mod.score(x);
    if (typeof value !== "bigint") throw Error("Expected a bigint.");
    return value;
  } catch (e) {
    if (!(e instanceof TypeError)) throw e;
  }
}

const inputs = [-(2n ** 160n), -(2n ** 130n) - 1n, 2n ** 130n + 1n, 2n ** 160n,
  ...Array.from({ length: 129 }, (_, i) => BigInt(i - 64))];
const dir = mkdtempSync(join(tmpdir(), "ts-verify-constructors-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = sources.map(([ts], i) => {
    const stem = join(dir, "construct" + i);
    writeFileSync(stem + ".ts", ts);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("ConstructorCases.lean", stems);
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
      const value = call(mod, x);
      if (value !== call(probe, x)) throw Error("Observation changed the result.");
      const state = probe.inspect();
      const holds = probe.test(x, value, value === undefined, ...state);
      every &&= holds;
      actual.push([stem, x, value ?? "TypeError", ...state.map(String), holds, probe.log.join(",")].join(" "));
    }
    if (every !== valid) throw Error("Unexpected contract verdict for " + stem);
  }
  compare(actual, modeled, "compiled constructor observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
