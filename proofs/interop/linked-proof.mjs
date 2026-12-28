// Closed graphs of emitted strict modules. The single-file typed erasure
// theorem has a different grammar and cannot be applied to this profile.
import assert from "node:assert/strict";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { isAbsolute, join, resolve } from "node:path";

const goals = ["binding", "result", "boundary", "callback", "mapped", "singleton", "mismatch"]
  .map(name => "CheckedLinked." + name).sort();

function validate(result, code, command, inputs, certificate) {
  assert.equal(result.schema, "js-lean.linked-report/1");
  assert.equal(result.profile, "linked-bigint-v1");
  assert.equal(result.mode, "strict-module");
  assert.equal(result.command, command);
  assert.equal(result.inputOrigin, "current");
  assert.equal(result.run.threads, 1);
  assert.equal(result.entry, inputs[0].module);
  assert.deepEqual(result.inputs, inputs, "linked proof used different inputs");
  assert.equal(result.certificateSha256, certificate.sha256);
  assert.deepEqual(Object.keys(result.proofAudit).sort(), goals);
  for (const theorem of ["external", "claims_iff", "mapBoundary", "badElement", "badResult"])
    assert(Object.hasOwn(result.modelAudit, "JsProof.Linked." + theorem));
  for (const audit of [result.proofAudit, result.modelAudit]) {
    for (const deps of Object.values(audit)) {
      assert(Array.isArray(deps) && (deps.length === 0 || (deps.length === 1 && deps[0] === "propext")),
        "unexpected linked proof dependencies");
    }
  }
  const { entryPoints, declarations, claims, violation } = result;
  const names = new Set(declarations.map(d => d.name));
  assert(names.size === declarations.length && entryPoints.length > 0);
  for (const name of entryPoints)
    assert(name.startsWith(result.entry + "::") && names.has(name));
  assert.equal(result.ok, code === 0);
  assert.equal(result.allProved, result.ok);
  assert.equal(result.status, code ? "refuted" : "proved");
  if (violation === null) {
    assert.equal(result.violationFromEntry, null);
    assert.deepEqual(claims.map(c => c.name), declarations.map(d => d.name));
    assert.equal(claims.every(c => c.verdict === "proved"), result.ok);
    for (const claim of claims) assert(claim.verdict === "proved" || claim.verdict === "refuted");
  } else {
    assert.equal(code, 1);
    assert.deepEqual(claims, []);
    assert(names.has(violation.function) && names.has(violation.target));
    assert.equal(result.violationFromEntry, entryPoints.includes(violation.function));
    assert(Array.isArray(violation.args) && Array.isArray(violation.actual));
    if (result.mapping && result.violationFromEntry) {
      assert.equal(violation.index, 0);
      assert.equal(violation.args.length, 1);
      assert(Array.isArray(violation.args[0]) && violation.args[0].length === 1);
    }
  }
}

// Reproducible fields only. Replay recomputes the verdict, theorem audit,
// graph, entry points and counterexample using the current files.
function stable(report) {
  const { command, run: { coldMs, proofMs, ...run }, ...rest } = report;
  return { ...rest, run };
}

function receipt(origin, evidence) {
  return JSON.stringify({ schema: "tsc-rs.javascript-lean.linked/1", origin, evidence }, null, 2) + "\n";
}

export function linkedCase(work, args, tools) {
  const { run, inputPair, compile, flags, fingerprint } = tools;
  const engine = process.env.JS_PROOF;
  assert(engine && isAbsolute(engine), "set JS_PROOF to the absolute path of a trusted js-proof");
  const action = args.shift(), directory = args.pop();
  assert(["verify", "replay"].includes(action) && args.length >= 2 && args.length % 2 === 0,
    "usage: node javascript-lean.mjs --linked verify|replay ENTRY.mts SPEC.json [DEP.mts SPEC.json ...] DIRECTORY");
  const files = [];
  for (let i = 0; i < args.length; i += 2)
    files.push(inputPair(args[i], args[i+1]));
  const compilers = compile(work, files);
  const pairs = [], inputs = [], sources = [];
  for (const [index, f] of files.entries()) {
    const contract = "contract-" + index + ".json";
    writeFileSync(join(work, contract), f.spec, { flag: "wx" });
    pairs.push(f.module, contract);
    inputs.push({ module: f.module, source: fingerprint(f.emitted), spec: fingerprint(f.spec) });
    sources.push({ name: f.name, typescript: fingerprint(f.sourceBytes) });
  }
  const origin = { sources, flags, compilers, inputs };
  const fresh = action === "verify", dest = resolve(directory);
  const bundle = join(fresh ? work : dest, "proof");
  const manifest = join(dest, "manifest.json");
  function prove(command) {
    const options = command === "verify" ? [...pairs, "--bundle", bundle] : [bundle, "--source", ...pairs];
    const out = run(work, engine, ["linked", command, ...options], [0, 1]);
    const result = JSON.parse(out.stdout);
    const certificate = readFileSync(join(bundle, "linked.json"));
    validate(result, out.status, command, inputs, fingerprint(certificate));
    return { result, certificate };
  }
  let expected;
  if (fresh) {
    mkdirSync(dest, { mode: 0o700 });
    expected = stable(prove("verify").result);
  } else {
    const raw = readFileSync(manifest, "utf8");
    const saved = JSON.parse(raw);
    assert.equal(raw, receipt(saved.origin, saved.evidence), "invalid linked manifest encoding");
    assert.deepEqual(saved.origin, origin, "linked source, contract, compiler or output changed");
    expected = saved.evidence;
  }
  const { result, certificate } = prove("replay");
  assert.deepEqual(stable(result), expected, "linked replay disagrees with saved evidence");
  if (fresh) {
    mkdirSync(join(dest, "proof"), { mode: 0o700 });
    writeFileSync(join(dest, "proof", "linked.json"), certificate, { flag: "wx" });
    writeFileSync(manifest, receipt(origin, expected), { flag: "wx" });
  }
  return { ...result, origin };
}
