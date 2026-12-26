import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const fixtures = [
  ["types.d.ts", `export type Count = (bigint | string) & bigint;
export declare namespace Types {
    export type Money = bigint;
    export type Truth = boolean;
    namespace Nested {
        type Rate = bigint;
    }
}
`],
  ["invoice.ts", `type Cash = import("./types.js", { with: { "resolution-mode": "import" } }).Types.Money;
type Rate = import("./types.js").Types.Nested.Rate;

function addFee(x: Cash): Cash {
    return x + 1n;
}
function addFee_ensures(x: Cash, result: Cash): boolean {
    return result === 1n + x;
}

export function invoice(x: Cash, count: import("./types.js").Count, rate: Rate): Cash {
    return addFee(x) * count * rate;
}
function invoice_ensures(x: Cash, count: bigint, rate: Rate, result: Cash): import("./types.js").Types.Truth {
    return result === x * count * rate + rate * count;
}
`],
  ["fault.ts", `export function price(x: import("./types.js", { with: { "resolution-mode": "require" } }).Types.Money): import("./types.js").Types.Money {
    return x * 3n;
}
function price_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
`],
];

const inputs = [-(2n ** 170n), -9n, -1n, 0n, 1n, 7n, 2n ** 170n];

function vectors(n) {
  if (!n) return [[]];
  const tail = vectors(n - 1);
  return inputs.flatMap(x => tail.map(xs => [x, ...xs]));
}

async function inspect(path, actual) {
  const stem = basename(path);
  const file = path + ".mjs";
  const js = readFileSync(file, "utf8");
  if (/\bimport\b|types\.js|resolution-mode/.test(js)) throw Error("Unexpected runtime type dependency");
  const names = [...js.matchAll(/function (\w+)\(/g)].map(match => match[1])
    .filter(name => !name.endsWith("_ensures"));
  const original = await import(pathToFileURL(file));
  const all = names.flatMap(name => [name, name + "_ensures"]);
  const hidden = all.filter(name => !Object.hasOwn(original, name));
  const extra = "\nexport { " + hidden.join(", ") + " };\n";
  writeFileSync(path + "-probe.mjs", js + extra);
  const probe = await import(pathToFileURL(path + "-probe.mjs"));
  let ok = true;
  const reports = [];
  for (const name of names) {
    const fn = probe[name], check = probe[name + "_ensures"];
    const visible = Object.hasOwn(original, name);
    const lines = [];
    let satisfies = true;
    for (const args of vectors(fn.length)) {
      const got = fn(...args);
      if (typeof got !== "bigint" || (visible && got !== original[name](...args))) {
        throw Error("Private inspection changed a result");
      }
      const holds = check(...args, got);
      if (typeof holds !== "boolean") throw Error("Invalid postcondition result");
      lines.push([stem, name, args.join(","), got, holds].join(" "));
      if (!holds) satisfies = false;
    }
    if (!satisfies) ok = false;
    reports.push([stem, name, visible, fn.length, satisfies].join(" "), ...lines);
  }
  actual.push([stem, names.length, ok].join(" "), ...reports);
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-import-types-"));
try {
  const types = join(dir, "empty");
  mkdirSync(types);
  const files = [];
  for (const [name, source] of fixtures) {
    if (readFileSync(new URL("../imports/" + name, import.meta.url), "utf8") !== source) {
      throw Error("Unexpected import type fixture " + name);
    }
    if (name === "types.d.ts") {
      writeFileSync(join(dir, name), source);
      continue;
    }
    // Only change the type resolution mode. All three cases have a
    // single candidate sibling and must erase to identical scripts.
    const base = name.slice(0, -3);
    for (const mode of ["import", "require", "inferred"]) {
      const attr = mode === "inferred" ? "" : ', { with: { "resolution-mode": "' + mode + '" } }';
      const variant = source.replace(/, \{ with: \{ "resolution-mode": "(import|require)" \} \}/g, attr);
      const path = join(dir, base + "_" + mode);
      writeFileSync(path + ".ts", variant);
      files.push(path);
    }
  }
  run(compiler, ["--ignoreConfig", "--singleThreaded", "--strict", "--noEmitOnError",
    "--target", "esnext", "--module", "esnext", "--moduleResolution", "bundler",
    "--typeRoots", types, "--removeComments", "--outDir", dir, ...files.map(path => path + ".ts")]);
  const scripts = new Map();
  for (const path of files) {
    const stem = basename(path).split("_")[0];
    const text = readFileSync(path + ".js", "utf8");
    if (scripts.has(stem) && scripts.get(stem) !== text) throw Error("Mode changed output");
    scripts.set(stem, text);
    renameSync(path + ".js", path + ".mjs");
  }
  const declaration = join(dir, "types.d.ts");
  const modeled = runLean("ImportTypeCases.lean", [declaration, ...files]);
  rmSync(declaration);
  const actual = [];
  for (const path of files) await inspect(path, actual);
  compare(actual, modeled, "import type observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
