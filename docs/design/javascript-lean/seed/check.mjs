// Run from any directory with the pinned Lean toolchain and Node available.
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const cwd = fileURLToPath(new URL(".", import.meta.url));
const build = mkdtempSync(join(tmpdir(), "js-lean-seed-"));
const read = file => readFileSync(join(cwd, file));
const report = {
  schema: "js-lean.seed/1", profile: "bigint-expression-ast", node: process.version,
  threads: 1, ms: {}, sources: {},
};

function lean(stage, args) {
  const start = process.hrtime.bigint();
  const child = spawnSync("lean", args, {
    cwd: build, encoding: "utf8", timeout: 90000, maxBuffer: 1 << 20,
    env: { ...process.env, LEAN_NUM_THREADS: "1", LEAN_PATH: build },
  });
  report.ms[stage] = Number((process.hrtime.bigint() - start) / 1000000n);
  if (child.error || child.status !== 0 || child.stderr.trim()) {
    throw new Error([stage, child.error?.message, child.signal, child.status,
      child.stdout, child.stderr].filter(x => x != null).join(" "));
  }
  return child.stdout.trimEnd();
}

try {
  // Run the two Lean stages and the observer against the same file snapshot.
  const modules = ["Core", "ShortCircuit", "Bridge"];
  const inputs = [...modules.map(name => name + ".lean"), "Check.lean", "check.mjs", "measure.mjs", "lean-toolchain"];
  const files = new Map(inputs.map(name => [name, read(name)]));
  for (const [name, bytes] of files) {
    report.sources[name] = createHash("sha256").update(bytes).digest("hex");
    writeFileSync(join(build, name), bytes, { flag: "wx" });
  }
  const assertStable = () => {
    for (const [name, bytes] of files) {
      if (!read(name).equals(bytes)) throw new Error("Source changed during verification: " + name);
    }
  };
  assertStable();
  report.toolchain = files.get("lean-toolchain").toString().trim();
  const { measure } = await import(pathToFileURL(join(build, "measure.mjs")).href);
  report.lean = lean("version", ["--version"]);
  if (!report.lean.startsWith("Lean (version " + report.toolchain.split(":v")[1] + ",")) {
    throw new Error("Unexpected Lean version");
  }
  const opts = ["-j1", "-M1024", "-DwarningAsError=true"];
  for (const name of modules) {
    if (lean("build_" + name, [...opts, "-o", join(build, name + ".olean"), name + ".lean"])) {
      throw new Error("Unexpected " + name + " output");
    }
  }
  const transcript = lean("check", [...opts, "Check.lean"]);
  assertStable();
  Object.assign(report, measure(transcript));
  process.exitCode = report.ok ? 0 : 1;
} catch (error) {
  report.ok = false;
  report.error = error.message;
  process.exitCode = 2;
} finally {
  rmSync(build, { recursive: true });
  console.log(JSON.stringify(report, null, 2));
}
