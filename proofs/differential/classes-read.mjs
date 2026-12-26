import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

// Execute only the pinned class example and its fixed arithmetic variants.
if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const fixture = String.raw`class Base {
    #n = 2n;

    get value(): bigint {
        return this.#n;
    }

    set value(v: bigint) {
        this.#n = v;
    }
}

class Child extends Base {
    #n = 1n;

    get value(): bigint {
        return super.value + this.#n;
    }

    set value(v: bigint) {
        super.value = v - this.#n;
    }
}

export function adjust(delta: bigint): bigint {
    const item = new Child();
    item.value = item.value + delta;
    return item.value;
}
`;
if (readFileSync(new URL("../objects/class.ts", import.meta.url), "utf8") !== fixture) {
  throw Error("Unexpected class fixture.");
}

const modules = [fixture];
for (const [base, shift] of [[2n ** 100n + 1n, -19n], [-(2n ** 128n + 1n), 37n], [0n, 0n]]) {
  for (const [get, set] of [["+", "-"], ["-", "+"]]) {
    for (const rhs of ["delta", "item.value + delta", "item.value - delta"]) {
      modules.push(fixture
        .replace("#n = 2n", "#n = " + base + "n")
        .replace("#n = 1n", "#n = " + shift + "n")
        .replace("super.value +", "super.value " + get)
        .replace("super.value = v -", "super.value = v " + set)
        .replace("item.value + delta", rhs));
    }
  }
}

const inputs = [0n, -1n, 1n, -3n, 3n, -(2n ** 53n + 1n), 2n ** 53n + 1n,
  -(2n ** 100n), 2n ** 100n, -(2n ** 256n + 1n), 2n ** 256n + 1n];
const dir = mkdtempSync(join(tmpdir(), "ts-verify-classes-read-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = modules.map((source, i) => {
    const stem = join(dir, "class" + i);
    writeFileSync(stem + ".ts", source);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("ClassReadCases.lean", stems);
  const actual = [];
  for (const stem of stems) {
    const { adjust } = await import(pathToFileURL(stem + ".mjs"));
    for (const v of inputs) {
      const n = adjust(v);
      if (typeof n !== "bigint") throw Error("Expected a bigint.");
      actual.push([stem, v, n].join(" "));
    }
  }
  compare(actual, modeled, "compiled class cases");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
