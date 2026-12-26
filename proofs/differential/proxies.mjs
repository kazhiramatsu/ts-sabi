import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

// The two literal modules match ObjectProxyReadTests.lean. Only their
// fresh compiler outputs are executed in Node.
if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const adjust = String.raw`interface Cell {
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
const scale = String.raw`interface Cell {
    y: bigint;
    x: bigint;
}

export function scale(cell: Cell, n: bigint): bigint {
    const p = new Proxy(cell, {
        set(t, prop, z: bigint, receiver) {
            t.y = (t.x - z) * t.y;
            return t.y === z;
        },
        get(t, prop, receiver) {
            return -t.y + n;
        }
    });
    p.x = n;
    return p.x;
}
`;
if (readFileSync(new URL("../objects/proxy.ts", import.meta.url), "utf8") !== adjust) {
  throw Error("Unexpected proxy fixture.");
}

function descriptor(value, flags) {
  return {
    value, writable: !!(flags & 1), enumerable: !!(flags & 2), configurable: !!(flags & 4),
  };
}
function bits(d) {
  if (!Object.hasOwn(d, "value")) throw Error("Expected a data descriptor.");
  return +d.writable + 2 * d.enumerable + 4 * d.configurable;
}
const inputs = [0n, 1n, -3n, 7n, 2n ** 100n + 31n];
function test(fn, rows) {
  for (let flags = 0; flags < 64; flags++) {
    for (const x of inputs) for (const y of inputs) for (const argument of inputs) {
      const cell = Object.create(null, {
        x: descriptor(x, flags),
        y: descriptor(y, flags >> 3),
      });
      let answer;
      try {
        answer = fn(cell, argument);
        if (typeof answer !== "bigint") throw Error("Expected a bigint result.");
      } catch (error) {
        if (!(error instanceof TypeError)) throw error;
        answer = "TypeError";
      }
      const d = Object.getOwnPropertyDescriptors(cell);
      if (Reflect.ownKeys(d).length !== 2 || Object.getPrototypeOf(cell) !== null) {
        throw Error("Unexpected object mutation.");
      }
      rows.push([answer, d.x.value, d.y.value, bits(d.x) + 8 * bits(d.y)].join(" "));
    }
  }
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-proxies-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const paths = [];
  for (const [name, source] of [["adjust", adjust], ["scale", scale]]) {
    const src = join(dir, name + ".ts"), emitted = join(dir, name + ".mjs");
    writeFileSync(src, source);
    run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
      "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
      "--typeRoots", typeRoots, "--outDir", dir, src]);
    renameSync(join(dir, name + ".js"), emitted);
    paths.push(src, emitted);
  }
  const modeled = runLean("ProxyCases.lean", paths);
  const rows = [];
  test((await import(pathToFileURL(paths[1]))).adjust, rows);
  test((await import(pathToFileURL(paths[3]))).scale, rows);
  compare(rows, modeled, "proxy calls and post-call descriptors");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
