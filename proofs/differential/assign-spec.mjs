import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const base = String.raw`interface Cell {
    x: bigint;
    y: bigint;
}

export function merge(dst: Cell, left: Cell, right: Cell): Cell {
    return Object.assign(dst, left, right, dst);
}

function merge_ensures(dst: Cell, left: Cell, right: Cell, result: Cell): boolean {
`;
const positive = base + String.raw`    return result === dst && (right === dst
        ? result.x === left.x && result.y === left.y
        : result.x === right.x && result.y === right.y);
}
`;
const negative = base + String.raw`    return result === dst && (right === dst
        ? (left === dst ? result.y === left.y : result.y === left.x)
        : result.y === right.y);
}
`;
for (const [name, source] of [["assignSpec", positive], ["assignSpecFault", negative]]) {
  if (readFileSync(new URL("../objects/" + name + ".ts", import.meta.url), "utf8") !== source) {
    throw Error("Unexpected assign-spec fixture.");
  }
}

const sources = [[positive, 3, true], [negative, 3, false]];
function add(count, args, post, valid) {
  const signature = count === 2 ? base.replaceAll(", right: Cell", "") : base;
  const program = signature.replace("dst, left, right, dst", args);
  sources.push([program + "    return " + post + ";\n}\n", count, valid]);
}
add(3, "dst, right, left, right, left", "result === dst && left.y === dst.y", true);
add(3, "dst, right, null, dst, left, undefined, right, dst",
  "right !== dst ? result.x === right.x : result.x === left.x", true);
add(3, "dst, left, dst, undefined, right", "result === left || result === right", false);
add(3, "dst, dst", "left !== dst || result.y === left.y", true);
add(2, "dst, null, left, undefined, dst",
  "dst === result && left.x === result.x && left.y === dst.y", true);
add(2, "dst, left", "result.x === left.y", false);
add(2, "dst, dst, dst", "left.x === dst.x", false);
add(2, "dst, left, dst, left", "result === left || left.y === dst.y", true);

function create(n, i) {
  const flags = n + i * 7, a = BigInt(i);
  const [x, y] = [[2n * a, 2n * a + 1n], [-(2n ** 130n) + a, 2n ** 131n - a],
    [13n, a], [0n, 0n]][n >> 4];
  const obj = Object.create(null);
  for (const key of (flags & 1 ? ["y", "x"] : ["x", "y"])) {
    Object.defineProperty(obj, key, {
      value: key === "x" ? x : y, writable: true, enumerable: true,
      configurable: !!(flags & (key === "x" ? 2 : 4)),
    });
  }
  if (!(flags & 8)) Object.preventExtensions(obj);
  return obj;
}

function state(obj) {
  const order = Reflect.ownKeys(obj).join(",");
  if ((order !== "x,y" && order !== "y,x") || Object.getPrototypeOf(obj) !== null) {
    throw Error("Unexpected heap shape.");
  }
  const { x, y } = Object.getOwnPropertyDescriptors(obj);
  for (const d of [x, y]) {
    if (!d.writable || !d.enumerable || typeof d.value !== "bigint") {
      throw Error("Unexpected property descriptor.");
    }
  }
  const flags = +(order === "y,x") + 2 * x.configurable + 4 * y.configurable + 8 * Object.isExtensible(obj);
  return [x.value, y.value, flags].join(" ");
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-assign-spec-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = sources.map(([ts], i) => {
    const stem = join(dir, "assign" + i);
    writeFileSync(stem + ".ts", ts);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("AssignSpecCases.lean", stems);
  const actual = [], indices = [0, 1, 2];
  for (const [i, stem] of stems.entries()) {
    const [, count, valid] = sources[i];
    actual.push(stem + " verify " + valid);
    const { merge } = await import(pathToFileURL(stem + ".mjs"));
    const source = readFileSync(stem + ".mjs", "utf8");
    writeFileSync(stem + "-post.mjs", source + "\nexport { merge_ensures as test };\n");
    const { test } = await import(pathToFileURL(stem + "-post.mjs"));
    let every = true;
    for (let n = 0; n < 64; n++) {
      for (const dst of indices) for (const src of indices) {
        for (const other of (count === 3 ? indices : [dst])) {
          const cells = indices.map(i => create(n, i));
          const args = [cells[dst], cells[src], cells[other]].slice(0, count);
          const result = merge(...args);
          const after = cells.map(state);
          const holds = test(...args, result);
          every &&= holds;
          actual.push([stem, n, dst, src, other, cells.indexOf(result), ...after, holds].join(" "));
        }
      }
    }
    if (every !== valid) throw Error("Unexpected contract verdict for " + stem);
  }
  compare(actual, modeled, "compiled assign-spec observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
