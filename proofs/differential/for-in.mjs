import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const fixture = String.raw`interface Bag {
    readonly [key: string]: bigint;
}

export function digits(obj: Bag): bigint {
    let acc = 0n;
    for (const key in obj) {
        acc = acc * 10n + obj[key];
    }
    return acc;
}
`;
if (readFileSync(new URL("../objects/forIn.ts", import.meta.url), "utf8") !== fixture) {
  throw Error("Unexpected for-in fixture.");
}

// Include the array-index boundary, noncanonical indices, an empty name,
// a lone surrogate, and names which would be special on Object.prototype.
const names = [
  "2", "10", "01", "0", "-0", "4294967294", "4294967295", "x", "other",
  "__proto__", "constructor", "toString", "", "7", "3.0", "+1",
  "\uD83D\uDE00", "\uD800", Symbol("x"), Symbol("2"),
];

function chain(n) {
  let parent = null;
  for (let r = n % 5; r >= 0; r--) {
    const object = Object.create(parent);
    for (let j = 0; j < names.length; j++) {
      const position = (n + r) % 2 === 0 ? j : names.length - 1 - j;
      const i = (Math.floor(n / 3) + 7 * r + position) % names.length;
      const code = ((n + 17) * (i + 7) + 11 * r + Math.floor(n / (r + 1)) +
        Math.floor(i / 3) + Math.floor(n / (i + 1))) % 23;
      if (n === 0 || (n === 2 && i < 18) || (n > 4 && code % 5 === 0)) continue;
      const enumerable = n === 1 ? false : n === 3 ? true : n === 4 ? r !== 0 : code % 4 !== 0;
      const descriptor = { enumerable, configurable: code % 3 !== 2 };
      if (!enumerable && code % 8 === 0) {
        descriptor.get = () => { throw Error("Hidden getter invoked."); };
      } else {
        const amount = BigInt((n + 1) * (r + 1) * (i + 1)) + (code % 7 === 0 ? 2n ** 130n : 0n);
        descriptor.value = code % 2 === 0 ? -amount : amount;
        descriptor.writable = code % 3 === 0;
      }
      Object.defineProperty(object, names[i], descriptor);
    }
    if ((r + n) % 2 !== 0) Object.preventExtensions(object);
    parent = object;
  }
  return parent;
}

const variants = [
  ["0n", "acc = acc * 10n + obj[key];"],
  ["-1n", "acc += obj[key];"],
  ["3n", "acc -= obj[key];"],
  ["1n", "acc *= obj[key];"],
  ["42n", "acc = acc * -2n + obj[key];"],
];
const dir = mkdtempSync(join(tmpdir(), "ts-verify-for-in-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = variants.map(([seed, stmt], i) => {
    const stem = join(dir, "enumerate" + i);
    const source = fixture.replace("let acc = 0n", "let acc = " + seed)
      .replace("acc = acc * 10n + obj[key];", stmt);
    writeFileSync(stem + ".ts", source);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");

  const modeled = runLean("ForInCases.lean", stems);
  const actual = [];
  for (const stem of stems) {
    const { digits } = await import(pathToFileURL(stem + ".mjs"));
    for (let n = 0; n < 384; n++) {
      const obj = chain(n);
      const order = [];
      for (const key in obj) order.push(names.indexOf(key));
      const value = digits(obj);
      if (typeof value !== "bigint") throw Error("Expected a bigint.");
      actual.push([stem, n, JSON.stringify(order), value].join(" "));
    }
  }
  compare(actual, modeled, "compiled for-in cases");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
