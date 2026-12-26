import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Construct the fixed inputs independently of the files on disk. No
// externally supplied TypeScript or JavaScript is executed here.
function source(form, init, expected, bits, arg = "x") {
  const expr = form === "expression";
  const klass = `class Local {
    #value: bigint;
    constructor(v: bigint) { this.#value = ${init}; }
    get value(): bigint { return this.#value; }
    same(other: object): boolean { return other instanceof Local; }
    owns(other: object): boolean { return #value in other; }
}`;
  const shared = form === "shared";
  const inner = (expr ? "const Box = " : "") + klass + (expr ? ";" : "");
  const declaration = shared ? "" : "    " + inner.replaceAll("\n", "\n    ") + "\n";
  const [a, b, c, d] = [1, 2, 4, 8].map(bit => bits & bit ? "" : "!");
  return `interface Cell {
    readonly value: bigint;
    same(other: object): boolean;
    owns(other: object): boolean;
}

${shared ? klass + "\n\n" : ""}export function make(x: bigint): Cell {
${declaration}    return new ${expr ? "Box" : "Local"}(${arg});
}

function make_ensures(x: bigint, result: Cell, earlier: Cell | undefined): boolean {
    return result.value === ${expected} && result.same(result) && result.owns(result) &&
        (earlier === undefined || (
            ${a}result.same(earlier) && ${b}result.owns(earlier) &&
            ${c}earlier.same(result) && ${d}earlier.owns(result)));
}
`;
}

const modules = [];
for (const [name, ts, valid] of [
  ["factorySpec", source("expression", "v + 1n", "x + 1n", 0), true],
  ["factoryLocal", source("declaration", "2n * v - 3n", "x + x - 3n", 0), true],
  ["factoryShared", source("shared", "5n - v", "5n - x", 15), true],
  ["factoryFault", source("shared", "v + 1n", "x + 1n", 0), false],
]) {
  if (readFileSync(new URL("../objects/" + name + ".ts", import.meta.url), "utf8") !== ts) {
    throw Error("Unexpected factory fixture.");
  }
  modules.push([ts, valid]);
}

// Change the constructor input, write, expected slope, and each of
// the four conditional tests independently of the other three.
for (const form of ["expression", "declaration", "shared"]) {
  const correct = form === "shared" ? 15 : 0;
  for (const fault of [0, 1, 2, 4, 8, 16]) {
    const ts = source(form, "3n - 2n * v", fault === 16 ? "5n - x" : "5n - 4n * x",
      correct ^ (fault & 15), "2n * x - 1n");
    modules.push([ts.replaceAll("Local", "Inner").replaceAll("#value", "#slot"), !fault]);
  }
}

function identity(a, b) {
  const p = Object.getPrototypeOf(a), q = Object.getPrototypeOf(b);
  const getter = proto => Object.getOwnPropertyDescriptor(proto, "value").get;
  return [a === b, p === q, p.constructor === q.constructor,
    a.same === b.same, a.owns === b.owns, getter(p) === getter(q)];
}

// Save the methods before changing the prototype. Compare the forged
// receiver and the detached original without changing later probes.
function extra(cell) {
  const proto = Object.getPrototypeOf(cell);
  const forged = Object.create(proto);
  const { same, owns } = cell;
  const getter = Object.getOwnPropertyDescriptor(proto, "value").get;
  const inspect = other => {
    let value;
    try {
      value = getter.call(other);
    } catch (error) {
      if (!(error instanceof TypeError)) throw error;
      value = "TypeError";
    }
    return [same.call(cell, other), owns.call(cell, other), value];
  };
  const fake = inspect(forged);
  try {
    Object.setPrototypeOf(cell, null);
    return [...fake, ...inspect(cell)];
  } finally {
    Object.setPrototypeOf(cell, proto);
  }
}

const inputs = [0n, 0n, 1n, 1n, -1n, 2n ** 160n, -(2n ** 160n),
  ...Array.from({ length: 17 }, (_, i) => BigInt(i - 8))];
const dir = mkdtempSync(join(tmpdir(), "ts-verify-factories-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = modules.map(([ts], i) => {
    const stem = join(dir, "factory" + i);
    writeFileSync(stem + ".ts", ts);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("FactoryCases.lean", stems);
  const actual = [];
  for (const [k, stem] of stems.entries()) {
    const [, valid] = modules[k];
    actual.push(stem + " verify " + valid);
    const { make } = await import(pathToFileURL(stem + ".mjs"));
    writeFileSync(stem + "-spec.mjs", readFileSync(stem + ".mjs", "utf8") +
      "\nexport { make_ensures as test };\n");
    const { test } = await import(pathToFileURL(stem + "-spec.mjs"));
    const cells = inputs.map(x => make(x));
    let every = true;
    for (const [i, cell] of cells.entries()) {
      if (!cell.same(cell) || !cell.owns(cell)) throw Error("Invalid self test.");
      for (let j = -1; j < i; j++) {
        const old = j < 0 ? undefined : cells[j];
        const bits = old ? [cell.same(old), cell.owns(old), old.same(cell), old.owns(cell)]
          : [false, false, false, false];
        const holds = test(inputs[i], cell, old);
        every &&= holds;
        actual.push([stem, i, j < 0 ? "none" : j, inputs[i], cell.value,
          ...bits, ...identity(cell, old ?? cell), holds].join(" "));
      }
      actual.push([stem, i, ...extra(cell)].join(" "));
    }
    if (every !== valid) throw Error("Unexpected factory contract verdict for " + stem);
  }
  compare(actual, modeled, "compiled factory observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
