import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

// Execute only these fixed modules, including JavaScript-only defaults
// and spreads where the TypeScript checker could reject a missing key.
if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const bodies = [
  "const [a, , { inner: [b = a + 1n] } = { inner: [] }, ...xs] = [x]; const [c = b] = xs; return c - 1n;",
  "const base = { k: x, other: 0n }; const { k, ...rest } = { ...base, k: -x }; const { k: gone = 1n, other = x } = { ...rest }; return other + gone - k;",
  "const a = { x }; const b = [a]; return b[0].x;",
  "const [a] = [x,]; const [b = x] = []; return a - -b;",
  "const [a, , , b = a, ...r] = [x]; const {c = b * a} = {}; return c;",
  "const [,,...r] = [0n, 1n, x]; return r[0];",
  "const [a = x,...r] = []; const [b = 4n] = [...r]; return a + b;",
  "const [a, ...r] = [x, x * x, x - 1n]; const [b, c] = r; return a + b - c;",
  "const {...copy} = { a: 0n, b: x }; const { a: out = x, b: y } = copy; return out + y * 2n;",
  "const { a: { b: [c, d = c + x] } } = { a: { b: [x] } }; return d;",
  "const [{a: [b = -x]} = {a: []}] = [undefined]; return b;",
  "const [a = x] = [0n]; const [b = a - 1n] = [undefined]; return b;",
  "const {z: a, z: b, ...r} = {z: x, y: x + 1n}; const {z = r.y} = r; return a + b + z;",
  "const [a = x, b = a * a, c = b - 1n] = []; return a * b + c;",
  "const a = {k: x}; const b = {k: -x}; const {...r} = {...a, ...b, ...undefined}; return r.k;",
  "const a = [x, 1n]; const b = [2n, ...a, ...a]; const [, ...c] = b; return c[2] - c[1];",
  "const [a = { x }] = [undefined]; const { x: y = -x } = a; return y;",
  "const [y, z] = [x, 2n]; return y * z;",
];
const fixtures = [
  ["destructuring", String.raw`export function unpack(x: bigint): bigint {
    const [first, , fallback = first + 2n, ...tail] = [x, 0n, undefined, 3n, 4n];
    const { pair: { left }, pivot, ...rest } = {
        pair: { left: first },
        pivot: fallback,
        right: tail[0]
    };
    const [u, , v] = [pivot, ...tail];
    const { right, key: original } = { ...rest, key: left };
    return original * right + u - v;
}

function unpack_ensures(x: bigint, result: bigint): boolean {
    return result === x * 3n + (x + 2n) - 4n;
}
`],
  ["destructuringFault", String.raw`export function twice(x: bigint): bigint {
    const [y, z] = [x, 2n];
    return y * z;
}

function twice_ensures(x: bigint, result: bigint): boolean {
    return result === x * 3n;
}
`],
];

const dir = mkdtempSync(join(tmpdir(), "ts-verify-destructuring-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const typed = fixtures.map(([name, source]) => {
    if (readFileSync(new URL("../objects/" + name + ".ts", import.meta.url), "utf8") !== source) {
      throw Error("Unexpected destructuring fixture " + name);
    }
    const stem = join(dir, name);
    writeFileSync(stem + ".ts", source);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...typed.map(stem => stem + ".ts")]);
  for (const stem of typed) renameSync(stem + ".js", stem + ".mjs");
  const modules = bodies.map((body, i) => {
    const stem = join(dir, "case" + i);
    writeFileSync(stem + ".mjs", "export function f(x) {" + body +
      "} function f_ensures(x, r) { return true; }");
    return stem;
  }).concat(typed);

  const domain = [...Array.from({ length: 257 }, (_, i) => BigInt(i) - 128n),
    2n ** 256n + 17n, -(2n ** 256n + 17n)];
  const modeled = runLean("DestructuringCases.lean", modules);
  const actual = [];
  for (const stem of modules) {
    const exports = Object.values(await import(pathToFileURL(stem + ".mjs")));
    if (exports.length !== 1) throw Error("Expected one exported function.");
    for (const x of domain) {
      const y = exports[0](x);
      if (typeof y !== "bigint") throw Error("Expected a bigint.");
      actual.push([stem, x, y].join(" "));
    }
  }
  compare(actual, modeled, "destructuring cases");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
