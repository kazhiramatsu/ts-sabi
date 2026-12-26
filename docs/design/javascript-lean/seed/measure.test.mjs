import { test } from "node:test";
import assert from "node:assert/strict";
import { expectedRows, measure } from "./measure.mjs";

const header = ["sound", "complete", "deterministic", "guarded_all", "eager_at_zero", "eager_wrong", "short_circuit", "and_bridge"]
  .map(name => "'Gates." + name + "' does not depend on any axioms");
const rows = expectedRows().map(pair => pair.join(" "));
const good = [...header, ...rows].join("\n");

test("keeps the known refutation separate from the status of the suite", () => {
  const report = measure(good);
  assert.equal(report.ok, true);
  assert.equal(report.differential.matches, 35);
  for (const marker of ["andFail", "leftFail", "rightFail"]) {
    assert.ok(rows.includes("obs " + marker + " 0 throw:RangeError"));
  }
  assert.deepEqual(report.claims.map(c => c.verdict), ["proved", "refuted"]);
  assert.ok(rows.includes("obs guarded 0 return:0"));
  assert.ok(rows.includes("obs eager 0 throw:RangeError"));
  assert.ok(rows.includes("obs eager -5 return:-8"));
});

test("detects an extra read even when the value is unchanged", () => {
  assert.ok(rows.includes("trace or 1 L return:-3"));
  assert.ok(rows.includes("trace and 3 LR throw:RangeError"));
  const report = measure(good.replace("trace or 1 L return:-3", "trace or 1 LR return:-3"));
  assert.equal(report.ok, false);
  assert.equal(report.differential.differences[0].id, "trace or 1");
});

test("reports the actual difference", () => {
  const report = measure(good.replace("obs guarded 0 return:0", "obs guarded 0 throw:RangeError"));
  assert.equal(report.ok, false);
  assert.deepEqual(report.differential.differences,
    [{ id: "obs guarded 0", node: "return:0", lean: "throw:RangeError" }]);
});

test("fails on a missing or duplicated theorem, observation or extra output", () => {
  for (const item of [header[0], rows[0]]) {
    assert.throws(() => measure(good.replace(item + "\n", "")), /Incomplete/);
    assert.throws(() => measure(good + "\n" + item), /Unexpected/);
  }
  assert.throws(() => measure(good + "\nobs other 0 return:0"), /Unexpected/);
  assert.throws(() => measure(good + "\nwarning"), /Unexpected/);
});

test("fails on unapproved dependencies, even when another one is allowed", () => {
  for (const name of ["sorryAx", "proof._native.native_decide.ax_1", "extra"]) {
    const result = good.replace("does not depend on any axioms", "depends on axioms: [propext, " + name + "]");
    assert.throws(() => measure(result), /Unexpected axiom/);
  }
});
