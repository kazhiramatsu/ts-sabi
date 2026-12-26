import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Only the fixed sources below are compiled. Source files in closures/
// are checked for drift, never loaded as executable input.
const box = `export function use(x: bigint): bigint {
    let hits = 0n;
    function Box(this: { value: bigint }, v: bigint) {
        this.value = new.target === Box ? v + x : v - x;
    }
    const Bound = Box.bind({ value: 0n }, 5n);
    Object.defineProperty(Bound, "prototype", {
        get() {
            hits += 1n;
            return Box.prototype;
        }
    });
    const item = Reflect.construct(Box, [5n], Bound);
    return item.value + hits;
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === 6n - x;
}`;
const arrow = `export function use(x: bigint): bigint {
    let hits = 0n;
    const arrow = (v: bigint) => v + x;
    const args = {
        get length() {
            hits += 1n;
            return 1;
        },
        0: x
    };
    try {
        Reflect.construct(arrow, args);
        return 0n;
    } catch {
        return x + hits;
    }
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}`;
const bound = box.replace("Box, [5n], Bound", "Bound, []").replace("6n - x", "5n + x");
const ordinary = box.replace("Box, [5n], Bound", "Box, [5n]").replace("6n - x", "5n + x");
const programs = [
  [box, "construct"],
  [bound, "boundConstruct"],
  [box.replace(": v - x;", ": v + x;"), "constructBroken"],
  [arrow, "arrowConstruct"],
  [arrow.replace("    const arrow", "    function Box() {}\n    const arrow")
    .replace("Reflect.construct(arrow, args)", "Reflect.construct(Box, args, arrow)")],
  [ordinary],
  [ordinary.replace("[5n]", "[x]").replace("5n + x", "2n * x")],
  [ordinary.replace("[5n]", "[x * x]").replace("5n + x", "x * x + x")],
  [bound.replace("}, 5n)", "}, x)").replace("5n + x", "x+x")],
  [bound.replace("}, 5n)", "}, -x)").replace("5n + x", "0n")],
  [bound.replace("v + x", "v * x").replace("5n + x", "5n * x")],
  [box.replace("[5n]", "[x]").replace("6n - x", "1n")],
  [box.replace("[5n]", "[x * x]").replace("6n - x", "x * x - x + 1n")],
  [box.replace("v - x", "v * x").replace("6n - x", "5n*x + 1n")],
  [box.replace("6n - x", "5n - x")],
  [arrow.replace("result === x", "result === x + 1n")],
];

function compile(dir) {
  const files = programs.map(([text, fixture], i) => {
    const source = text + "\n";
    if (fixture && readFileSync(new URL("../closures/" + fixture + ".ts", import.meta.url), "utf8") !== source) {
      throw Error("Unexpected constructor fixture " + fixture);
    }
    const stem = join(dir, "construct-" + i);
    writeFileSync(stem + ".ts", source);
    return stem;
  });
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...files.map(path => path + ".ts")]);
  return files;
}

// Run the original first. Check its result against a separately
// instrumented copy recording prototype lookup, receiver and newTarget.
function instrument(js) {
  let copy = js.replace("hits += 1n;", `
    __trace.push("get");
    hits += 1n;
    __trace.push("hits=" + hits);`);
  if (js.includes("const arrow")) {
    copy = copy.replace(/catch\s*\{/, `catch (reason) {
      if (!(reason instanceof TypeError)) throw reason;
      __trace.push("TypeError");`);
  } else {
    copy = copy.replace("const Bound = Box.bind({ value: 0n },", `
      const ignored = { value: 0n };
      const Bound = Box.bind(ignored,`);
    copy = copy.replace("this.value =", `
      if (this === ignored || Object.getPrototypeOf(this) !== Box.prototype) throw Error("Receiver");
      const id = new.target === Box ? "Box" : new.target === Bound ? "Bound" : "unknown";
      __trace.push(id + "(" + v + ")");
      this.value =`);
    copy = copy.replace("return item.value + hits;", `
      if (ignored.value !== 0n || Object.getPrototypeOf(item) !== Box.prototype) throw Error("Prototype");
      const field = Object.getOwnPropertyDescriptor(item, "value");
      if (!field.writable || !field.enumerable || !field.configurable) throw Error("Descriptor");
      __trace.push("value=" + field.value);
      return item.value + hits;`);
  }
  return "export const __trace = [];\n" + copy;
}

const large = 2n ** 128n + 1n;
const inputs = [-large, -5n, -2n, 0n, 1n, 3n, 5n, large];
const dir = mkdtempSync(join(tmpdir(), "ts-verify-construct-"));
try {
  const files = compile(dir);
  const modeled = runLean("ClosureConstructCases.lean", files);
  const actual = [];
  for (const [i, stem] of files.entries()) {
    const js = readFileSync(stem + ".js", "utf8");
    const expose = "\nexport { use_ensures };\n";
    writeFileSync(stem + ".mjs", js + expose);
    writeFileSync(stem + "-trace.mjs", instrument(js) + expose);
    const { use, use_ensures } = await import(pathToFileURL(stem + ".mjs"));
    const { use: traced, __trace } = await import(pathToFileURL(stem + "-trace.mjs"));
    for (const x of inputs) {
      __trace.length = 0;
      const value = use(x);
      if (typeof value !== "bigint" || traced(x) !== value) throw Error("Instrumented result differs");
      actual.push([i, x, value, use_ensures(x, value), __trace.join("/")].join(" "));
    }
  }
  compare(actual, modeled, "compiled constructor outcomes, getter effects, newTarget and receivers");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
