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
const dir = mkdtempSync(join(tmpdir(), "ts-verify-case-boundary-"));
try {
  const empty = join(dir, "empty");
  const input = join(dir, "boundary.ts");
  mkdirSync(empty);
  for (const [binary, label] of compilers) {
    // In this checkout tsc-rs transforms one UTF-16 code unit and the
    // reference compiler transforms the first Unicode scalar.
    const [cap, uncap] = label === "tsc-rs" ? ["𐐨xx", "𐐀xx"] : ["𐐀xx", "𐐨xx"];
    writeFileSync(input, [
      "type Matches<A, B> = [A] extends [B] ? [B] extends [A] ? true : false : false;",
      "type Verify<T extends true> = T;",
      `type First = Verify<Matches<Capitalize<"𐐨xx">, "${cap}">>;`,
      `type Second = Verify<Matches<Uncapitalize<"𐐀xx">, "${uncap}">>;`,
      'type All = Verify<Matches<Uppercase<"𐐨xx">, "𐐀XX">>;',
    ].join("\n") + "\n");
    run(binary, ["--ignoreConfig", "--strict", "--singleThreaded", "--noEmit", "--noResolve",
      "--target", "esnext", "--module", "esnext", "--moduleDetection", "force",
      "--typeRoots", empty, "--pretty", "false", input]);
    console.log(`${label} gives Capitalize<"𐐨xx"> = "${cap}" and Uncapitalize<"𐐀xx"> = "${uncap}".`);
  }
} finally {
  rmSync(dir, { recursive: true, force: true });
}
