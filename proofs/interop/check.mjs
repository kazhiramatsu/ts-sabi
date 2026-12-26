// Optional end-to-end test. Each invocation of js-proof runs its own Lean kernel.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import {
  mkdtempSync, readFileSync, rmSync, writeFileSync,
} from "node:fs";
import { join, relative, resolve } from "node:path";
import { tmpdir } from "node:os";
import { testTyped } from "./typed-proof.mjs";

const work = mkdtempSync(join(resolve(tmpdir()), "javascript-lean-tests-"));
const script = join(import.meta.dirname, "javascript-lean.mjs");
const text = readFileSync(join(import.meta.dirname, "share.mts"), "utf8");
const spec = readFileSync(join(import.meta.dirname, "share.spec.json"), "utf8");
const source = join(work, "share.mts");
const contract = join(work, "contract.json");
const safe = join(work, "safe");
const fault = join(work, "fault");

const flags = process.argv.slice(2);
assert(flags.length === 0 || (flags.length === 1 && flags[0] === "--typed"));
const typed = flags.length === 1;

function check(action, dest, code, expectedError, env = process.env, opts = flags) {
  const out = spawnSync(process.execPath, [script, ...opts, action, source, contract, dest],
    { encoding: "utf8", env });
  if (out.error) throw out.error;
  assert.equal(out.status, code, out.stderr + out.stdout);
  if (code === 2) {
    assert.equal(out.stdout, "");
    assert.match(out.stderr, expectedError);
    return;
  }
  assert.equal(out.stderr, "");
  const result = JSON.parse(out.stdout);
  assert.equal(result.mode, "replay");
  assert.equal(result.proofAudit.kernel, true);
  assert.equal(result.summary.declarations, 2);
  assert.deepEqual(result.claims.map(c => [c.name, c.exported, c.verdict]), [
    ["unit", false, "proved"], ["share", true, code ? "refuted" : "proved"],
  ]);
  if (typed) {
    assert.equal(result.typed.profile, "typed-bigint-erasure-v1");
    assert.equal(result.typed.theorem, "TypedReceipt.verdict");
    assert.equal(result.typed.counterexample, "TypedReceipt.witness");
    assert.equal(result.typed.model, result.run.model);
    assert.deepEqual(result.typed.axioms["TypedReceipt.verdict"], ["propext"]);
    assert.deepEqual(result.typed.axioms["TypedReceipt.witness"], ["propext"]);
    assert.equal(Object.keys(result.typed.axioms).length, 10);
  } else {
    assert.equal(Object.hasOwn(result, "typed"), false);
  }
  return result;
}

try {
  writeFileSync(contract, spec);
  writeFileSync(source, text);
  check("verify", safe, 2, /ENOENT/, { ...process.env, TMPDIR: join(work, "missing") });
  for (const directive of ["@ts-nocheck", "@ts-ignore", "@ts-expect-error", "@TS-NoCheck"]) {
    writeFileSync(source, "// " + directive + "\n" + text.replace(": bigint {", ": string {"));
    check("verify", safe, 2, /diagnostic suppression/);
  }
  writeFileSync(source, Buffer.from(text, "utf16le"));
  check("verify", safe, 2, /UTF-8/);
  writeFileSync(source, text);
  const good = check("verify", safe, 0, undefined, { ...process.env, TMPDIR: relative(process.cwd(), work) });
  if (typed) testTyped(work, process.env.JS_PROOF, good.run);
  check("replay", safe, 2, /different proof profile/, process.env, typed ? [] : ["--typed"]);
  const replayed = check("replay", safe, 0);
  assert.equal(replayed.certificateSha256, good.certificateSha256);
  check("verify", safe, 2, /EEXIST/);
  const path = join(safe, "manifest.json");
  const saved = readFileSync(path, "utf8");
  for (const extra of ['"status": "refuted"', '"replay": null']) {
    writeFileSync(path, "{" + extra + "," + saved.slice(1));
    check("replay", safe, 2, /invalid manifest encoding/);
  }
  if (typed) {
    const forged = JSON.parse(saved);
    forged.typed.extension.TypedErasure = "0".repeat(64);
    writeFileSync(path, JSON.stringify(forged, null, 2) + "\n");
    check("replay", safe, 2, /typed proof changed/);
  }
  writeFileSync(path, saved);

  // Type-only edits must invalidate the TS receipt even if the emitted JS is identical.
  writeFileSync(source, text.replaceAll(": bigint", ": (bigint)"));
  check("replay", safe, 2, /source, contract, compiler or output changed/);
  writeFileSync(source, text);
  writeFileSync(contract, spec + "\n");
  check("replay", safe, 2, /source, contract, compiler or output changed/);

  writeFileSync(contract, spec);
  writeFileSync(source, text.replace("groups && unit(groups)", "84n / groups"));
  check("replay", safe, 2, /source, contract, compiler or output changed/);
  const bad = check("verify", fault, 1);
  assert.deepEqual(bad.claims[1].witness, { args: ["0n"], completion: { throw: "RangeError" } });

  writeFileSync(source, text);
  writeFileSync(join(safe, "proof", "source.mjs"), "\n", { flag: "a" });
  check("replay", safe, 2, /certificate-mismatch/);

  if (typed) {
    // A type assertion disappears in JS. This TS reader cannot justify it.
    writeFileSync(source, text.replace("groups && unit(groups)", "(groups as bigint) && unit(groups)"));
    check("verify", join(work, "unsupported"), 2, /Lean rejected .*TypedReceipt/);
  }
  writeFileSync(source, text.replace("84n / groups", "84n / 1"));
  check("verify", join(work, "ill-typed"), 2, /tsc-rs failed/);
  console.log("Verified and replayed both modules. Rejected stale TS, JS and spec, modified proof input, compiler error and output reuse.");
} finally {
  rmSync(work, { recursive: true, force: true });
}
