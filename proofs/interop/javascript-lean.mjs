// Run an independent javascript-lean checker on the exact bytes emitted by
// tsc-rs. The optional typed check also reads the original TS in Lean.
import assert from "node:assert/strict";
import { isUtf8 } from "node:buffer";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import {
  closeSync, cpSync, mkdirSync, mkdtempSync, openSync, readFileSync, readSync, rmSync, writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { basename, isAbsolute, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { linkedCase } from "./linked-proof.mjs";
import { checkTyped } from "./typed-proof.mjs";

const root = fileURLToPath(new URL("../../", import.meta.url));
const tempRoot = resolve(tmpdir());
const flags = [
  "--ignoreConfig", "--strict", "--singleThreaded", "--target", "esnext",
  "--module", "esnext", "--moduleDetection", "force", "--typeRoots", "empty",
  "--noResolve", "--noEmitOnError", "--pretty", "false",
];

function fingerprint(data) {
  return { bytes: data.length, sha256: createHash("sha256").update(data).digest("hex") };
}

// Hash the two compiler binaries in bounded space.
function compilerId(file) {
  const hash = createHash("sha256");
  const buffer = Buffer.allocUnsafe(256 * 1024);
  const fd = openSync(file, "r");
  let bytes = 0;
  try {
    for (;;) {
      const n = readSync(fd, buffer);
      if (!n) break;
      hash.update(buffer.subarray(0, n));
      bytes += n;
    }
  } finally {
    closeSync(fd);
  }
  return { bytes, sha256: hash.digest("hex") };
}

function run(cwd, executable, args, accepted) {
  const out = spawnSync(executable, args, {
    cwd, encoding: "utf8", maxBuffer: 16 * 1024 * 1024,
    env: {
      ...process.env, TMPDIR: tempRoot, TMP: tempRoot, TEMP: tempRoot,
      TSRS_FAST: "0", RUST_TEST_THREADS: "1", LEAN_NUM_THREADS: "1",
    },
  });
  if (out.error) throw out.error;
  if (!accepted.includes(out.status))
    throw Error(basename(executable) + " failed (" + (out.signal ?? out.status) + ")\n" +
      (out.stdout + out.stderr).slice(0, 2048));
  return out;
}

function inputPair(source, contract) {
  const name = basename(source);
  assert(/^[A-Za-z0-9_$][A-Za-z0-9_$.-]*\.mts$/.test(name) && !name.endsWith(".d.mts"),
    "expected an ASCII .mts implementation file");
  const module = name.slice(0, -4) + ".mjs";
  const sourceBytes = readFileSync(source);
  assert(isUtf8(sourceBytes) && !sourceBytes.includes(0), "expected UTF-8 TypeScript without NUL bytes");
  assert(!/@ts-(?:nocheck|ignore|expect-error)/i.test(sourceBytes.toString("utf8")),
    "TypeScript diagnostic suppression is unsupported");
  const spec = readFileSync(contract);
  return { name, module, sourceBytes, spec };
}

function compile(work, files) {
  const compilers = {};
  const names = files.map(f => f.name);
  assert.equal(new Set(names.map(n => n.toLowerCase())).size,names.length,"duplicate module name");
  for (const f of files) writeFileSync(join(work, f.name), f.sourceBytes, { flag: "wx" });
  mkdirSync(join(work, "empty"));
  for (const [label, path] of [
    ["rust", "target/release/tsc-rs"], ["reference", "target/typescript7/bin/tsc"],
  ]) {
    const exe = join(root, path);
    const out = run(work, exe, [...flags, "--outDir", label, ...names], [0]);
    assert.equal(out.stdout + out.stderr, "", "unexpected compiler diagnostics");
    compilers[label] = compilerId(exe);
    for (const f of files) {
      const output = readFileSync(join(work, label, f.module));
      if (f.emitted) assert(f.emitted.equals(output), "tsc-rs and TypeScript 7 emitted different bytes for " + f.name);
      else f.emitted = output;
    }
  }
  for (const f of files) writeFileSync(join(work, f.module), f.emitted, { flag: "wx" });
  return compilers;
}

function checked(work, engine, mode, bundle, input) {
  const args = mode === "verify"
    ? ["verify", input.module, "--bundle", bundle]
    : ["replay", bundle, "--source", input.module];
  const out = run(work, engine, [...args, "--spec", "contract.json"], [0, 1]);
  const r = JSON.parse(out.stdout);
  assert.equal(r.schema, "js-lean.report/1");
  assert.equal(r.profile, "pure-bigint-v1");
  assert.equal(r.mode, mode);
  assert.equal(r.run.threads, 1);
  assert.equal(r.proofAudit.kernel, true);
  assert.equal(r.proofAudit.fileTheorem, "Checked.file_result");
  assert.equal(r.proofAudit.goal, "Checked.module_claims");
  assert.deepEqual(r.errors, []);
  const declarations = r.claims.length;
  assert(declarations > 0 && new Set(r.claims.map(c => c.name)).size === declarations,
    "empty or duplicate claims");
  assert.deepEqual(r.inputs, [{ ...input, declarations }], "proof used different input");
  for (const c of r.claims) {
    assert.equal(c.theorem, r.proofAudit.goal);
    assert.equal(c.evidence, "lean-full-source");
    assert(c.verdict === "proved" || (c.verdict === "refuted" && c.witness));
  }
  const refuted = r.claims.filter(c => c.verdict === "refuted").length;
  assert.deepEqual(r.summary, {
    declarations, proved: declarations - refuted, refuted, unknown: 0, unclassifiedFiles: 0,
  });
  assert.equal(out.status, refuted ? 1 : 0);
  assert.equal(r.ok, !refuted);
  assert.equal(r.status, refuted ? "refuted" : "proved");
  assert.equal(r.certificateSha256, fingerprint(readFileSync(join(bundle, "certificate.json"))).sha256);
  return r;
}

// A receipt has one encoding. Reject duplicate keys and extra top-level
// verdicts that could make other JSON readers display contradictory results.
function receipt(origin, verification, replay, typed) {
  const schema = typed === undefined ? "tsc-rs.javascript-lean/1" : "tsc-rs.javascript-lean.typed/1";
  return JSON.stringify({ schema, origin, verification, replay, typed }, null, 2) + "\n";
}

function runCase(work, args) {
  if (args[0] === "--linked")
    return linkedCase(work, args.slice(1), { run, inputPair, compile, flags, fingerprint });
  const requireTyped = args[0] === "--typed";
  if (requireTyped) args.shift();
  const [action, source, contract, path] = args;
  const engine = process.env.JS_PROOF;
  assert(args.length === 4 && ["verify", "replay"].includes(action),
    "usage: node javascript-lean.mjs [--typed] verify|replay FILE.mts SPEC.json DIRECTORY");
  assert(engine && isAbsolute(engine), "set JS_PROOF to the absolute path of a trusted js-proof");
  const file = inputPair(source, contract);
  const compilers = compile(work, [file]);
  const { name, module, sourceBytes, emitted, spec } = file;
  writeFileSync(join(work, "contract.json"), spec);
  const input = { mode: "strict-module", module, source: fingerprint(emitted), spec: fingerprint(spec) };
  const origin = { name, typescript: fingerprint(sourceBytes), flags, compilers, input };
  const dest = resolve(path);
  const fresh = action === "verify";
  const bundle = join(fresh ? work : dest, "proof");
  const manifest = join(dest, "manifest.json");
  let previous;
  let priorTyped;
  const stable = ({ mode, resources, ...evidence }) => evidence;
  if (fresh) {
    mkdirSync(dest, { mode: 0o700 });
    previous = checked(work, engine, "verify", bundle, input);
  } else {
    const raw = readFileSync(manifest, "utf8");
    const saved = JSON.parse(raw);
    assert(raw === receipt(saved.origin, saved.verification, saved.replay, saved.typed),
      "invalid manifest encoding");
    assert.equal(Object.hasOwn(saved, "typed"), requireTyped, "different proof profile");
    priorTyped = saved.typed;
    assert.deepEqual(saved.origin, origin, "source, contract, compiler or output changed");
    previous = saved.verification;
    assert.equal(previous.mode, "verify");
    assert.equal(saved.replay.mode, "replay");
    assert.deepEqual(stable(previous), stable(saved.replay), "inconsistent saved evidence");
  }
  const replay = checked(work, engine, "replay", bundle, input);
  assert.deepEqual(stable(replay), stable(previous), "replay disagrees with verification");
  const typed = requireTyped
    ? checkTyped(work, engine, replay, bundle, module, sourceBytes, emitted, spec)
    : undefined;
  if (!fresh) assert.deepEqual(typed, priorTyped, "typed proof changed");
  if (fresh) {
    cpSync(bundle, join(dest, "proof"), { recursive: true, force: false, errorOnExist: true });
    writeFileSync(manifest, receipt(origin, previous, replay, typed), { flag: "wx" });
  }
  return { ...replay, origin, typed };
}

function main() {
  const work = mkdtempSync(join(tempRoot, "tsc-js-lean-"));
  try {
    return runCase(work, process.argv.slice(2));
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
}

try {
  const report = main();
  console.log(JSON.stringify(report, null, 2));
  process.exitCode = report.ok ? 0 : 1;
} catch (error) {
  console.error(error.message);
  process.exitCode = 2;
}
