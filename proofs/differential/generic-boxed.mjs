import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { run, typeCompilers } from "./runner.mjs";

// Run directly with node proofs/differential/generic-boxed.mjs.
// The Lean object domain contains object and function references. These
// primitive calls fall outside it and contribute no Lean proof or match.
if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const compilers = typeCompilers();
if (compilers.length !== 2) throw Error("Set TS_VERIFY_REFERENCE_TSC to the TypeScript 7 executable.");

// Execute only the fixed selector and client, even if choose.ts grows.
const selector = `export function both<T extends object, U extends object>(x: T, y: U): U {
    return x && y;
}
`;
const client = `import { both } from "./choose.js";

// Type arguments are erased. The three falsy primitives remain unboxed.
export const expected = { ok: true };
export const byNumber: typeof expected = both<Number, typeof expected>(-0, expected);
export const byString: typeof expected = both<String, typeof expected>("", expected);
export const byBoolean: typeof expected = both<Boolean, typeof expected>(false, expected);
export const byObject: typeof expected = both(new Number(-0), expected);
`;
const read = name => readFileSync(new URL("../generics/" + name, import.meta.url), "utf8");
assert.ok(read("choose.ts").includes(selector), "Unexpected both definition");
assert.equal(read("boxedClient.ts"), client);

const dir = mkdtempSync(join(tmpdir(), "ts-verify-generic-boxed-"));
try {
  mkdirSync(join(dir, "empty"));
  writeFileSync(join(dir, "package.json"), '{"type":"module"}');
  writeFileSync(join(dir, "choose.ts"), selector);
  writeFileSync(join(dir, "boxedClient.ts"), client);
  for (const [compiler, label] of compilers) {
    const out = join(dir, label);
    run(compiler, ["--ignoreConfig", "--singleThreaded", "--strict", "--noEmitOnError",
      "--target", "esnext", "--module", "esnext", "--moduleResolution", "bundler",
      "--noResolve", "--typeRoots", join(dir, "empty"), "--outDir", out,
      join(dir, "choose.ts"), join(dir, "boxedClient.ts")]);
    const m = await import(pathToFileURL(join(out, "boxedClient.js")));
    assert.equal(m.expected.ok, true);
    assert.equal(m.byObject, m.expected);
    for (const [result, primitive] of [[m.byNumber, -0], [m.byString, ""], [m.byBoolean, false]]) {
      assert.ok(Object.is(result, primitive));
      assert.equal(result.ok, undefined);
    }
    console.log(`${label} --strict accepted the client. Node returned -0, "", false and the expected object.`);
  }
  console.log("These three primitive arguments are outside Lean's object domain.");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
