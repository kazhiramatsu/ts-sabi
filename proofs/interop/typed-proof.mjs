// Load only the M1 sources that were used to produce the JS certificate.
// Rebuild them from bytes in a fresh directory with an isolated Lean path.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { copyFileSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";

const seed = ["Core", "ShortCircuit", "Bridge"];
const base = [
  ...seed, "Syntax", "Source", "Contract", "Frontend", "Machine", "Correspondence",
  "Embedding", "Contracts", "Certificate", "Protocol",
];
const m1 = [...base, "Audit", "Instance", "Replay", "Individual"];
const local = ["TypedErasureSyntax", "TypedErasure", "TypedReceipt"];

function hash(data) {
  return createHash("sha256").update(data).digest("hex");
}

function snapshot(dir, root, run) {
  const pin = readFileSync(join(root, "lean-toolchain"));
  assert.equal(pin.toString().trim(), "leanprover/lean4:v4.37.1");
  assert.equal(run.toolchain, pin.toString().trim());
  writeFileSync(join(dir, "lean-toolchain"), pin);
  const sources = m1.map(name => {
    const file = name + ".lean";
    const bytes = readFileSync(join(root, seed.includes(name) ? "seed" : "lean", file));
    writeFileSync(join(dir, file), bytes);
    return name + "=" + hash(bytes);
  });
  sources.push("toolchain=" + hash(pin));
  const model = hash(sources.join("\n"));
  assert.equal(model, run.model, "M1 sources differ from the checked JS model");
  const extension = {};
  for (const name of local) {
    const file = name + ".lean";
    const bytes = readFileSync(join(import.meta.dirname, file));
    writeFileSync(join(dir, file), bytes);
    extension[name] = hash(bytes);
  }
  return { model, extension };
}

function lean(dir, args) {
  const env = { ...process.env, LEAN_NUM_THREADS: "1", LEAN_PATH: dir };
  delete env.LEAN_SRC_PATH;
  delete env.LEAN_SYSROOT;
  const child = spawnSync("lean", ["-j1", "-M1024", "-DwarningAsError=true", ...args], {
    cwd: dir, encoding: "utf8", timeout: 300000, maxBuffer: 16 * 1024 * 1024,
    env,
  });
  if (child.error) throw child.error;
  if (child.status !== 0 || child.stderr)
    throw Error("Lean rejected " + args.at(-1) + "\n" + (child.stderr + child.stdout).slice(0, 2048));
  return child.stdout.trimEnd();
}

function auditAxioms(lines, expected) {
  const axioms = {};
  assert.equal(new Set(expected).size, expected.length);
  assert.equal(lines.length, expected.length);
  for (const [i, name] of expected.entries()) {
    const start = "'" + name + "' ";
    assert(lines[i].startsWith(start), "invalid Lean audit for " + name);
    const deps = lines[i].slice(start.length);
    if (deps === "does not depend on any axioms") axioms[name] = [];
    else {
      assert.equal(deps, "depends on axioms: [propext]", "unapproved axioms for " + name + ": " + deps);
      axioms[name] = ["propext"];
    }
  }
  return axioms;
}

function audit(out, expected, label) {
  const lines = out.split("\n");
  const data = lines.pop();
  assert(data.startsWith(label + " "), "missing Lean echo");
  return { data: JSON.parse(data.slice(label.length + 1)), axioms: auditAxioms(lines, expected) };
}

// The smoke tests use fixed TS/JS pairs, independently of the production
// receipt and the caller's inputs. The driver invokes this only in tests.
export function testTyped(work, engine, run) {
  const dir = join(work, "typed-tests");
  mkdirSync(dir);
  snapshot(dir, dirname(engine), run);
  for (const name of [...base, ...local.slice(0, -1)]) {
    assert.equal(lean(dir, ["-o", name + ".olean", "./" + name + ".lean"]), "");
  }
  for (const file of ["share.mts", "share.spec.json", "fixtures/share.mjs",
    "fixtures/bad/guarded.mts", "fixtures/bad/guarded.mjs", "fixtures/bad/guarded.spec.json",
    "fixtures/fixed/guarded.mts", "fixtures/fixed/guarded.mjs"]) {
    mkdirSync(dirname(join(dir, file)), { recursive: true });
    copyFileSync(join(import.meta.dirname, file), join(dir, file));
  }
  for (const [name, count] of [["TypedErasureAudit", 16], ["TypedErasureTests", 7]]) {
    const filename = name + ".lean";
    const code = readFileSync(join(import.meta.dirname, filename), "utf8");
    writeFileSync(join(dir, filename), code);
    const expected = Array.from(code.matchAll(/^#print axioms (\S+)$/gm), x => x[1]);
    assert.equal(expected.length, count);
    if (name === "TypedErasureTests") assert.equal(code.match(/^example :/gm).length, 55);
    auditAxioms(lean(dir, ["./" + filename]).split("\n"), expected);
  }
}

export function checkTyped(work, engine, report, bundle, name, ts, js, spec) {
  const dir = join(work, "kernel");
  mkdirSync(dir);
  assert(ts.length <= 65536, "typed input exceeds 64 KiB");
  const origin = snapshot(dir, dirname(engine), report.run);
  const certificate = readFileSync(join(bundle, "certificate.json"));
  assert.equal(hash(certificate), report.certificateSha256);
  const { tickets, module } = JSON.parse(certificate);
  assert.equal(module, name);
  const files = {
    "input.mts": ts, "module.txt": name, "source.mjs": js, "contract.json": spec,
    "tickets.json": JSON.stringify(tickets),
  };
  for (const [file, content] of Object.entries(files))
    writeFileSync(join(dir, file), content);

  assert.equal(lean(dir, ["--version"]), report.run.lean, "M1 and TypeScript Lean versions differ");
  function compile(name) {
    return lean(dir, ["-o", name + ".olean", "./" + name + ".lean"]);
  }
  for (const name of [...base, "Instance", ...local.slice(0, -1)])
    assert.equal(compile(name), "", "unexpected output in " + name);
  const m = audit(compile("Replay"), ["Checked.binding", "Checked.module_claims", "Checked.file_result"], "data");
  assert.equal(m.data.allProved, report.ok);
  assert.deepEqual(m.data.tickets, tickets);
  assert.deepEqual(m.data.declarations, report.claims.map(({name, offset, exported, params, domain, pre, post}) =>
    ({ name, offset, exported, params, domain, pre, post })));
  const t = audit(compile("TypedReceipt"), [
    "TypedErasure.equivalent", "TypedErasure.bridge", "TypedErasure.counterexampleAt",
    "TypedReceipt.aligned", "TypedReceipt.bound", "TypedReceipt.verdict", "TypedReceipt.witness",
  ], "snapshot");
  assert.deepEqual(t.data, [name, ts.toString(), js.toString(), spec.toString()]);
  return {
    profile: "typed-bigint-erasure-v1", theorem: "TypedReceipt.verdict",
    counterexample: "TypedReceipt.witness", ...origin, axioms: { ...m.axioms, ...t.axioms },
  };
}
