// TypeScript checks the argument types in all four graphs. A caller must
// additionally establish the precondition of its imported function.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { cpSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";

const work = mkdtempSync(join(resolve(tmpdir()), "linked-interop-"));
const script = join(import.meta.dirname, "javascript-lean.mjs");
const dir = join(work, "inputs");
const alias = ["batch", "entry", "math"];
const safe = ["entry", "math"];
const unsafe = ["unsafe", "math"];
const callback = ["unsafe-batch", "math"];

function check(mode, modules, dest, code, error) {
  const pairs = modules.flatMap(n => [join(dir,n+".mts"), join(dir,n+".spec.json")]);
  const out = spawnSync(process.execPath,
    [script, "--linked", mode, ...pairs, join(work,dest)], { encoding: "utf8" });
  if (out.error) throw out.error;
  assert.equal(out.status, code, out.stderr + out.stdout);
  if (error) {
    assert.equal(out.stdout, "");
    assert.match(out.stderr, error);
    return;
  }
  assert.equal(out.stderr, "");
  const r = JSON.parse(out.stdout);
  assert.equal(r.command, "replay");
  assert.equal(r.inputOrigin, "current");
  assert.equal(r.profile, "linked-bigint-v1");
  assert.equal(r.ok, code === 0);
  assert.equal(r.origin.sources.length, modules.length);
  assert.deepEqual(r.inputs.map(i => i.module), modules.map(n => n + ".mjs"));
  assert.equal(r.entryPoints.length, 1);
  for (const name of ["binding","result","boundary","callback","mapped","singleton","mismatch"])
    assert(Array.isArray(r.proofAudit["CheckedLinked."+name]));
  return r;
}

function changed(file, transform, command) {
  const target = join(dir,file), original = readFileSync(target,"utf8");
  const updated = transform(original);
  assert.notEqual(updated, original);
  writeFileSync(target, updated);
  try { command(); }
  finally { writeFileSync(target, original); }
}

try {
  cpSync(join(import.meta.dirname,"linked"), dir, {recursive:true});
  check("verify", ["entry","math","math"], "twice", 2, /duplicate module name/);
  changed("math.mts", s => "// @ts-nocheck\n" + s,
    () => check("verify", safe, "suppressed", 2, /diagnostic suppression/));
  changed("entry.mts", s => s.replace("divide(x)", "divide(true)"),
    () => check("verify", safe, "types", 2, /tsc-rs failed/));
  const direct = check("verify", safe, "direct", 0);
  assert.deepEqual(direct.entryPoints, ["entry.mjs::guarded"]);
  assert.equal(direct.imports[0].local, "divide");
  assert.equal(direct.imports[0].target, "math.mjs::quotient");
  assert.equal(direct.mapping, null);
  const mapped = check("verify", alias, "mapped", 0);
  assert.deepEqual(mapped.entryPoints, ["batch.mjs::quotients"]);
  assert.equal(mapped.mapping.callback, "selected");
  assert.equal(mapped.mapping.importBinding, "guarded");
  assert.equal(mapped.mapping.target, "entry.mjs::guarded");
  assert.equal(mapped.mapping.aliases[0].init, "guarded");
  assert.equal(mapped.claims.length, 3);
  assert.equal(check("replay", alias, "mapped", 0).certificateSha256, mapped.certificateSha256);
  const mismatch = /linked source, contract, compiler or output changed/;
  changed("math.mts", s => s.replaceAll(": bigint", ": (bigint)"),
    () => check("replay", alias, "mapped", 2, mismatch));
  changed("math.spec.json", s => s + "\n",
    () => check("replay", alias, "mapped", 2, mismatch));
  check("replay", ["batch","math","entry"], "mapped", 2, mismatch);
  const illegal = check("verify", unsafe, "illegal", 1);
  assert.equal(illegal.violationFromEntry, true);
  assert.equal(illegal.violation.function, "unsafe.mjs::unguarded");
  assert.equal(illegal.violation.target, "math.mjs::quotient");
  assert.deepEqual(illegal.violation.actual, ["0n"]);
  const bad = check("verify", callback, "callback", 1);
  assert.equal(bad.violationFromEntry, true);
  assert.equal(bad.violation.function, "unsafe-batch.mjs::quotients");
  assert.equal(bad.violation.target, "math.mjs::quotient");
  assert.equal(bad.violation.index, 0);
  assert.deepEqual(bad.violation.args, [["0n"]]);
  assert.deepEqual(bad.violation.actual, ["0n"]);
  assert.deepEqual(check("replay", callback, "callback", 1).violation, bad.violation);
  const manifest = join(work, "callback", "manifest.json");
  const saved = JSON.parse(readFileSync(manifest,"utf8"));
  saved.evidence.violation.index = 1;
  writeFileSync(manifest, JSON.stringify(saved, null, 2)+"\n");
  check("replay", callback, "callback", 2, /linked replay disagrees/);
  console.log("Linked modules passed the direct, callback, counterexample and replay checks.");
} finally {
  rmSync(work, { recursive: true, force: true });
}
