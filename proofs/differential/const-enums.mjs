import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const fixtures = [
  ["enumConst", `const enum Flag {
    Read = 1 << 0,
    Write = 1 << 1,
    Both = Read | Write,
    Next,
    Prefix = "read",
    Label = Prefix + "y",
}

export function quote(x: bigint): bigint {
    return Flag.Label === "ready" && Flag.Both === 3
        ? x + BigInt(Flag.Next) - BigInt(Flag.Read)
        : x + BigInt(Flag.Write);
}

function quote_ensures(x: bigint, result: bigint): boolean {
    return result === x + 3n;
}
`, true],
  ["enumConstSigned", `const enum Offset {
    Debt = -7,
    Next,
    Double = Next * 2,
}

export function adjust(x: bigint): bigint {
    return 2n * x + BigInt(Offset.Next) + BigInt(Offset["Next"]) - BigInt(Offset.Double);
}

function adjust_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
`, true],
  ["enumConstFault", `const enum Price {
    Base = 5,
    Total,
}

export function fee(x: bigint): bigint {
    return x + BigInt(Price.Total);
}

function fee_ensures(x: bigint, result: bigint): boolean {
    return result === x + 5n;
}
`, false],
];
const modules = [];
for (const [name, source] of fixtures) {
  if (readFileSync(new URL("../objects/" + name + ".ts", import.meta.url), "utf8") !== source) {
    throw Error("Unexpected const enum fixture " + name);
  }
  modules.push(source);
}

// Execute only these pinned programs and fixed expressions. Alternate
// immediate constants, failed first comparisons and unselected branches.
for (const value of [
  "0", "1", "-7", "4294967294", "-4294967295", "1 << 31", "3 << 24", "-4 >> 1",
  "4294967295 & 3", "3 ^ 7", "~0", "(7 * 3) % 4", "-17 % 4", "+15",
]) {
  modules.push(fixtures[2][1].replace("Base = 5", "Base = " + value));
}
for (const op of ["===", "!=="]) {
  for (const test of ["===", "!=="]) {
    for (const literal of ["Write", "Read", "Both", "Next"]) {
      modules.push(fixtures[0][1].replace("Label ===", "Label " + op)
        .replace("Both ===", "Both " + test)
        .replace("BigInt(Flag.Write)", "BigInt(Flag." + literal + ")"));
    }
  }
}

function value(v) {
  if (typeof v === "string") return "s" + v;
  if (Number.isSafeInteger(v) && !Object.is(v, -0)) return "n" + v;
  throw Error("Unexpected erased literal");
}

const inputs = [-(2n ** 180n), -11n, -1n, 0n, 1n, 4n, 9n, 2n ** 180n];
const dir = mkdtempSync(join(tmpdir(), "ts-verify-const-enum-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = modules.map((source, i) => {
    const stem = join(dir, "const-enum" + i);
    writeFileSync(stem + ".ts", source);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("ConstEnumCases.lean", stems);
  const actual = [];
  for (const [i, stem] of stems.entries()) {
    const code = readFileSync(stem + ".mjs", "utf8");
    const name = code.match(/export function (\w+)/)[1];
    const original = await import(pathToFileURL(stem + ".mjs"));

    if (Object.keys(original).join() !== name) throw Error("Unexpected public binding");

    if (/\b(?:Flag|Offset|Price)\b/.test(code)) throw Error("Residual enum binding");

    // Count the actual replacement sites in source order, then trace the
    // evaluated subset in a second copy. No probe touches the original.
    const constants = [];
    const traced = code.replace(/BigInt\((-?\d+)\)|("[a-z]+"|-?\d+)(?= (?:===|!==))/g,
      (_, number, operand) => {
        const literal = number ?? operand;
        constants.push(value(JSON.parse(literal)));
        const wrapped = "observe(" + literal + ")";
        return number === undefined ? wrapped : "BigInt(" + wrapped + ")";
      });
    const prefix = "export const log = [];\nfunction observe(v) { log.push(v); return v; }\n";
    writeFileSync(stem + "-traced.mjs", prefix + traced + "\nexport { " + name + "_ensures as spec };");
    const probe = await import(pathToFileURL(stem + "-traced.mjs"));
    const lines = [];
    let every = true;
    for (const x of inputs) {
      probe.log.length = 0;
      const result = original[name](x);
      if (result !== probe[name](x)) throw Error("Probe changed result");
      const holds = probe.spec(x, result);
      every &&= holds;
      lines.push([stem, x, result, holds, probe.log.map(value).join("|")].join(" "));
    }
    if (i < fixtures.length && fixtures[i][2] !== every) throw Error("Unexpected const enum verdict");
    actual.push(stem + " verify " + every, stem + " constants " + constants.join("|"), ...lines);
  }
  compare(actual, modeled, "const enum observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
