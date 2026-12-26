import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const program = String.raw`interface Cell {
    x: bigint;
    y: bigint;
}

export function adjust(target: Cell, delta: bigint): bigint {
    const view = new Proxy(target, {
        get(t) {
            return t.y;
        },
        set(t, key, value: bigint) {
            t.y = t.y + value;
            return value !== 0n;
        }
    });
    view.x = delta;
    return view.x;
}
`;
const signature = String.raw`
function adjust_ensures(
    before: Cell,
    delta: bigint,
    after: Cell,
    result: bigint | undefined,
    frozenX: boolean,
    writableY: boolean,
    calls: string
): boolean {
`;
const positive = program + signature + String.raw`    return after.x === before.x &&
        (writableY ? after.y === before.y + delta : after.y === before.y) &&
        (writableY && delta !== 0n && (!frozenX || delta === before.x)
            ? calls === "set,get"
            : calls === "set") &&
        (writableY && delta !== 0n &&
            (!frozenX || (delta === before.x && before.y + delta === before.x))
            ? result === after.y
            : result === undefined);
}
`;
const negative = program + signature + String.raw`    return result === undefined ? after.y === before.y : true;
}
`;
for (const [name, source] of [["proxySpec", positive], ["proxySpecFault", negative]]) {
  if (readFileSync(new URL("../objects/" + name + ".ts", import.meta.url), "utf8") !== source) {
    throw Error("Unexpected proxy-spec fixture.");
  }
}

const sources = [[positive, "+", true], [negative, "+", false]];
for (const sign of ["+", "-"]) {
  for (const [verdict, condition] of [
    ["value === 0n", "delta === 0n"], ["value !== 0n", "delta !== 0n"],
    ["true", "true"], ["false", "false"],
  ]) {
    if (sign === "+" && verdict === "value !== 0n") continue;
    const text = positive.replace("t.y + value", "t.y " + sign + " value")
      .replaceAll("before.y + delta", "before.y " + sign + " delta")
      .replace("value !== 0n", verdict).replaceAll("delta !== 0n", condition);
    sources.push([text, sign, true]);
  }
}
sources.push([positive.replace('calls === "set"', 'calls === "set,get"'), "+", false]);

function descriptor(n, flags) {
  return { value: n, writable: !!(flags & 1), enumerable: !!(flags & 2), configurable: !!(flags & 4) };
}
function bits(d) {
  if (!Object.hasOwn(d, "value")) throw Error("Expected a data property.");
  return +d.writable + 2 * d.enumerable + 4 * d.configurable;
}

function observe(mod, probe, sign, n) {
  const delta = n & 64 ? 0n : n & 2 ? -(2n ** 130n) : 17n;
  const x = n & 128 ? delta : delta + 1n;
  const desired = n & 256 ? x : x + 1n;
  const y = sign === "+" ? desired - delta : desired + delta;
  function runCall(fn) {
    const target = Object.create(null, { x: descriptor(x, n), y: descriptor(y, n >> 3) });
    let result;
    try {
      result = fn(target, delta);
      if (typeof result !== "bigint") throw Error("Expected a bigint.");
    } catch (e) {
      if (!(e instanceof TypeError)) throw e;
    }
    const fields = Object.getOwnPropertyDescriptors(target);
    if (Reflect.ownKeys(fields).length !== 2 || Object.getPrototypeOf(target) !== null) {
      throw Error("Unexpected heap mutation.");
    }
    return [target, result, bits(fields.x) + 8 * bits(fields.y)];
  }

  const [after, result, flags] = runCall(mod.adjust);
  probe.calls.length = 0;
  const [observed, checked, bitsAfter] = runCall(probe.adjust);
  if (result !== checked || flags !== bitsAfter || after.x !== observed.x || after.y !== observed.y) {
    throw Error("Observation changed the outcome.");
  }
  const calls = probe.calls.join(",");
  const holds = probe.test({ x, y }, delta, after, result, !(n & 5), !!(n & 8), calls);
  return [after.x, after.y, result ?? "TypeError", flags, calls, holds].join(" ");
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-proxy-spec-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = sources.map(([ts], i) => {
    const stem = join(dir, "proxy" + i);
    writeFileSync(stem + ".ts", ts);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("ProxySpecCases.lean", stems);
  const actual = [];
  for (const [i, stem] of stems.entries()) {
    const [, sign, valid] = sources[i];
    actual.push(stem + " verify " + valid);
    const mod = await import(pathToFileURL(stem + ".mjs"));
    const instrumented = readFileSync(stem + ".mjs", "utf8")
      .replace("get(t) {", 'get(t) { calls.push("get");')
      .replace("set(t, key, value) {", 'set(t, key, value) { calls.push("set");');
    writeFileSync(stem + "-observed.mjs", instrumented +
      "\nexport const calls = []; export { adjust_ensures as test };\n");
    const probe = await import(pathToFileURL(stem + "-observed.mjs"));
    for (let n = 0; n < 512; n++) actual.push(stem + " " + n + " " + observe(mod, probe, sign, n));
  }
  compare(actual, modeled, "compiled proxy-spec observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
