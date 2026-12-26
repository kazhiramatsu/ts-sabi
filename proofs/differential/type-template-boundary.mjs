import { strict as assert } from "node:assert";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { run, typeCompilers } from "./runner.mjs";

// Keep a genuine compiler disagreement outside the accepted proof domain.
// No emission or JS execution is needed to expose this difference.
if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const compilers = typeCompilers();
assert.equal(compilers.length, 2, "Set TS_VERIFY_REFERENCE_TSC to the TypeScript 7 executable.");
const dir = mkdtempSync(join(tmpdir(), "ts-verify-template-boundary-"));
try {
  const empty = join(dir, "empty");
  const input = join(dir, "boundary.ts");
  mkdirSync(empty);
  for (const [binary, label] of compilers) {
    // A single UTF-16 unit at the edge of a fixed literal may split a
    // valid surrogate pair. The two compilers disagree on those matches.
    const splits = label === "tsc-rs";
    const high = splits ? "'\\ud83d'" : "false";
    const low = splits ? "'\\udce6'" : "false";
    writeFileSync(input, [
      "type Test<T extends true> = T;",
      "type Eq<A,B> = [A] extends [B] ? [B] extends [A] ? true : false : false;",
      "type First<T> = T extends `\\ud83d${infer C}` ? C : false;",
      "type Last<T> = T extends `${infer C}\\udce6` ? C : false;",
      "type Sep<T> = T extends `${infer A}\\udce6${infer B}` ? [A, B] : false;",
      "type Sep2<T> = T extends `${infer A}\\ud83d${infer B}` ? [A, B] : false;",
      `type T1 = Test<Eq<First<'📦'>, ${low}>>;`,
      `type T2 = Test<Eq<Last<'📦'>, ${high}>>;`,
      `type T3 = Test<Eq<Sep<'📦'>, ${splits ? "[" + high + ", '']" : "false"}>>;`,
      `type T4 = Test<Eq<Sep2<'📦'>, ${splits ? "['', " + low + "]" : "false"}>>;`,
      "type T5 = Test<Eq<Sep<'xy\\udce6'>, ['xy','']>>;",
      "type T6 = Test<Eq<Sep2<'xy\\ud83d'>, ['xy','']>>;",
      "type T7 = Test<Eq<First<'\\ud83dQ'>, 'Q'>>;",
      "type T8 = Test<Eq<Last<'Q\\udce6'>, 'Q'>>;",
    ].join("\n") + "\n");
    run(binary, ["--ignoreConfig", "--strict", "--singleThreaded", "--noEmit", "--noResolve",
      "--target", "esnext", "--module", "esnext", "--moduleDetection", "force",
      "--typeRoots", empty, "--pretty", "false", input]);
    console.log(`${label} ${splits ? "splits" : "preserves"} a surrogate pair in the four literal patterns.`);
  }
} finally {
  rmSync(dir, { recursive: true, force: true });
}
