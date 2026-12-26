import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean, typeCompilers } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

const sources = [];
function fixture(stem, contracts) {
  const path = new URL("../guards/" + stem + ".ts", import.meta.url);
  sources.push({ text: readFileSync(path, "utf8"), contracts });
}
fixture("typeGuards", [
  ["isText", "unknown", "string"],
  ["isObject", "unknown", "object"],
  ["isPresent", "unknown", "{}"],
  ["isAbsent", "unknown", "null | undefined"],
  ["isScalar", "unknown", "string | number | bigint | boolean | symbol"],
  ["isZero", "unknown", "0 | 0n"],
  ["isEmpty", "string | null", '""'],
  ["isTrue", "boolean | undefined", "true"],
  ["isNumber", "unknown", "number"],
  ["isEitherZero", "unknown", "0"],
  ["neverCalled", "never", "never"],
]);
fixture("typeGuardsFault", [
  ["includesNull", "unknown", "object"],
  ["missesFunctions", "unknown", "object"],
  ["missesEmpty", "string | undefined", "string"],
  ["missesNaN", "unknown", "number"],
  ["missesNegativeZero", "unknown", "0"],
  ["missesInfinity", "unknown", "number"],
  ["includesZero", "unknown", "false"],
  ["present", "unknown", "{}"],
]);

// Generate the cross product independently of the Lean parser and
// classifier. Both directions of failure occur for several annotations.
const bodies = [
  "return !!x;", "return !(x && true);", "return !!(x || false);",
  "return x === x;", "return x !== x;", "return Number.isFinite(x);",
  "return Number.isNaN(x);", "return Object.is(x, -0);", "return Object.is(0, x);",
  "return 0 === x || x === 0n;", 'return x === "" || x === false;',
  'return typeof x === "object";', 'return "function" === typeof x;',
  "return undefined == x;", "return x !== null && undefined !== x;",
  "if (x) { return true; } else { return x === 0; }",
];
for (const target of ["number", "0", "object", "{}", "never", "unknown", "null | undefined",
  'false | 0 | 0n | "" | null | undefined']) {
  const contracts = bodies.map((_, i) => ["probe" + i, "unknown", target]);
  const text = bodies.map((body, i) =>
    "export function probe" + i + "(x: unknown): x is " + target + " { " + body + " }").join("\n");
  sources.push({ text, contracts });
}

function belongs(type, x) {
  return type.split(" | ").some(t => {
    switch (t) {
      case "unknown": return true;
      case "never": return false;
      case "{}": return x !== null && x !== undefined;
      case "object": return x !== null && (typeof x === "object" || typeof x === "function");
      case "null": return x === null;
      case "false": return x === false;
      case "true": return x === true;
      case "0": return x === 0;
      case "0n": return x === 0n;
      case '""': return x === "";
      default: return typeof x === t;
    }
  });
}

const labels = ["emptyText", "text", "zeroNumber", "number", "zeroBig", "big",
  "falsity", "truth", "symbol", "null", "undef", "object", "fn", "nan", "negZero", "infinity"];
function revoked(target) {
  const { proxy, revoke } = Proxy.revocable(target, {});
  revoke();
  return proxy;
}
const inputs = ["", "a", 0, 1, 0n, 1n, false, true, Symbol(), null, undefined, {}, () => {},
  NaN, -0, Infinity, -Infinity, Number.MIN_VALUE, 2n ** 180n, -(2n ** 180n),
  "\ud800", "😀", Symbol("s"), [], Object.create(null), class C {}, revoked({}), revoked(() => {}),
  { [Symbol.toPrimitive]() { throw Error("Unexpected conversion"); } }, Object(0), Object(false), new Date(0)];

const dir = mkdtempSync(join(tmpdir(), "ts-verify-type-guard-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = sources.map(({ text }, i) => {
    const stem = join(dir, "guard" + i);
    writeFileSync(stem + ".ts", text);
    return stem;
  });
  const paths = stems.map(stem => stem + ".ts");
  const env = { ...process.env, GOMAXPROCS: "1", RAYON_NUM_THREADS: "1" };
  for (const [binary] of typeCompilers()) {
    const emit = binary === compiler ? ["--outDir", dir] : ["--noEmit"];
    run(binary, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
      "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
      "--typeRoots", typeRoots, ...emit, ...paths], env);
  }
  const modeled = runLean("TypeGuardCases.lean", paths);
  const actual = [];
  for (const [i, stem] of stems.entries()) {
    renameSync(stem + ".js", stem + ".mjs");
    const mod = await import(pathToFileURL(stem + ".mjs"));
    const { contracts } = sources[i];
    if (Object.keys(mod).join() !== contracts.map(([name]) => name).sort().join())
      throw Error("Unexpected export set");
    for (const [name, domain, target] of contracts) {
      let verdict = "ok";
      const called = inputs.some(x => belongs(domain, x));
      const rows = [];
      for (const [j, x] of inputs.entries()) {
        const inside = belongs(domain, x), expected = belongs(target, x);
        const result = mod[name](x);
        if (typeof result !== "boolean") throw Error("Unexpected type guard result");
        if (inside && result !== expected && verdict === "ok") {
          if (j >= labels.length) throw Error("Missing representative");
          verdict = [labels[j], result, expected].join(":");
        }
        rows.push([i, name, j, called, inside, expected, result]);
      }
      for (const row of rows) actual.push([...row, verdict].join(" "));
    }
  }
  compare(actual, modeled, "type-guard observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
