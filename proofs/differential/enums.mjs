import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const fixtures = [
  ["enumSpec", `enum Flags {
    None,
    Read = 1 << 0,
    Write = 1 << 1,
    Both = Read | Write,
    Same = Both,
    Extra,
    Label = "ready",
}

export function choose(x: bigint): bigint {
    return Flags[Flags.Both] === "Same" && Flags.Label === "ready" &&
        !Object.hasOwn(Flags, Flags.Label) ? x + BigInt(Flags.Extra) : 0n;
}

function choose_ensures(x: bigint, result: bigint): boolean {
    return result === x + 4n;
}
`, true],
  ["enumStrings", `enum State {
    Prefix = "state",
    Active = Prefix + "-on",
    Idle = State.Prefix + "-off",
    Alias = Active,
}

export function score(x: bigint): bigint {
    return State.Alias === "state-on" && State.Idle === "state-off" &&
        !Object.hasOwn(State, State.Active) ? 2n * x - 5n : 0n;
}

function score_ensures(x: bigint, result: bigint): boolean {
    return result === x * 2n - 5n;
}
`, true],
  ["enumSigned", `enum Offset {
    Debt = -7,
    Next,
    Mask = ~Offset.Debt,
    High = -1 >>> 0,
}

export function adjust(x: bigint): bigint {
    return Offset[-6] === "Next" && Offset[Offset.High] === "High" &&
        Offset.Mask === 6 ? x + BigInt(Offset.Next) : 0n;
}

function adjust_ensures(x: bigint, result: bigint): boolean {
    return result === x - 6n && result < x;
}
`, true],
  ["enumFault", `enum Mode {
    Start = 1,
    Alias = Start,
}

export function wrong(x: bigint): bigint {
    return Mode[Mode.Start] === "Start" ? x : 2n * x;
}

function wrong_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
`, false],
];
const modules = [];
for (const [name, source] of fixtures) {
  if (readFileSync(new URL("../objects/" + name + ".ts", import.meta.url), "utf8") !== source) {
    throw Error("Unexpected enum fixture " + name);
  }
  modules.push(source);
}

// Only the pinned modules and these literal variants are executed.
for (const value of [
  "0", "1", "-7", "4294967294", "-4294967295", "1 << 31", "3 << 24", "-1 >>> 0",
  "-4 >> 1", "4294967295 & 3", "3 ^ 7", "~0", "(7 * 3) % 4", "-17 % 4", "+15",
]) {
  for (const name of ["Start", "Alias"]) {
    modules.push(fixtures[3][1].replace("Start = 1", "Start = " + value)
      .replace('=== "Start"', '=== "' + name + '"'));
  }
}
for (const value of ["ready", "Same", "3", "03", "toString"]) {
  modules.push(fixtures[0][1].replaceAll("ready", value));
}

function entry(key, value) {
  if (typeof value === "string") return key + "=s" + value;
  if (Number.isSafeInteger(value) && !Object.is(value, -0)) return key + "=n" + value;
  throw Error("Unexpected enum value");
}

function own(table) {
  if (Object.getPrototypeOf(table) !== Object.prototype || !Object.isExtensible(table)) {
    throw Error("Unexpected enum object");
  }
  return Reflect.ownKeys(table).map(key => {
    const desc = Object.getOwnPropertyDescriptor(table, key);
    if (!desc.writable || !desc.enumerable || !desc.configurable) throw Error("Unexpected descriptor");
    return entry(key, desc.value);
  }).join("|");
}

const inputs = [-(2n ** 180n), -11n, -1n, 0n, 1n, 4n, 9n, 2n ** 180n];
const dir = mkdtempSync(join(tmpdir(), "ts-verify-enum-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = modules.map((source, i) => {
    const stem = join(dir, "enum" + i);
    writeFileSync(stem + ".ts", source);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("EnumCases.lean", stems);
  const actual = [];
  for (const [i, stem] of stems.entries()) {
    const code = readFileSync(stem + ".mjs", "utf8");
    const name = code.match(/export function (\w+)/)[1];
    const original = await import(pathToFileURL(stem + ".mjs"));

    if (Object.keys(original).join() !== name) throw Error("Unexpected public binding");

    // Inspect the ordinary table in one copy. A separate Proxy records
    // initialization writes without changing the original module.
    const owner = code.match(/^var (\w+);/)[1];
    const exposed = code + "\nexport { " + owner + " as table, " + name + "_ensures as spec };";
    writeFileSync(stem + "-ordinary.mjs", exposed);
    const reference = await import(pathToFileURL(stem + "-ordinary.mjs"));
    const traced = 'export const log = [];\n' + exposed.replace(" = {}", ` = new Proxy({}, {
      set(target, key, value, receiver) {
        log.push([key, value]);
        return Reflect.set(target, key, value, receiver);
      }
    })`);
    writeFileSync(stem + "-traced.mjs", traced);
    const probe = await import(pathToFileURL(stem + "-traced.mjs"));
    const keys = own(reference.table);
    const writes = () => probe.log.map(([k, v]) => entry(k, v)).join("|");
    const log = writes();
    const lines = [];
    let every = true;
    for (const x of inputs) {
      const result = original[name](x);
      if (result !== reference[name](x) || result !== probe[name](x) ||
          keys !== own(probe.table) || keys !== own(reference.table) || log !== writes()) {
        throw Error("Enum table changed or instrumentation affected result");
      }
      const holds = reference.spec(x, result);
      every &&= holds;
      lines.push([stem, x, result, holds].join(" "));
    }
    if (i < fixtures.length && fixtures[i][2] !== every) throw Error("Unexpected enum verdict");
    actual.push(stem + " verify " + every, stem + " writes " + log, stem + " own " + keys, ...lines);
  }
  compare(actual, modeled, "enum observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
