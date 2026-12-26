import { spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { delimiter, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const proofs = fileURLToPath(new URL("../", import.meta.url));
export const compiler = join(proofs, "../target/release/tsc-rs");

export function run(binary, args, env = process.env, input = "") {
  const result = spawnSync(binary, args, { cwd: proofs, env, input, encoding: "utf8", maxBuffer: 16 * 1024 * 1024 });
  if (result.status !== 0) {
    throw Error([result.stderr, result.stdout, result.error].filter(Boolean).join("\n") || binary + " failed");
  }
  return result.stdout;
}

// Direct invocations can run with only tsc-rs. The KPI harness also
// requires the independent TypeScript 7 check for type-only comparisons.
export function typeCompilers() {
  const compilers = [[compiler, "tsc-rs"]];
  const override = process.env.TS_VERIFY_REFERENCE_TSC;
  const reference = override ? resolve(override) : join(proofs, "../target/typescript7/bin/tsc");
  if (override || process.env.TS_VERIFY_LEAN_BATCH === "1" || existsSync(reference)) {
    if (!/^Version 7\./.test(run(reference, ["--version"]))) throw Error("Expected TypeScript 7");
    compilers.push([reference, "TypeScript 7"]);
  }
  return compilers;
}

// The fixture supplies a fixed Lean entry point and any input paths.
// LEAN_PATH selects a checked build. Otherwise make a private build of
// the transitively imported local modules under proofs/.
export function runLean(file, args = [], input = "") {
  if (!/^[A-Za-z]\w*\.lean$/.test(file)) throw Error("Invalid differential fixture name");
  const supplied = process.env.LEAN_PATH;
  const bundled = process.env.TS_VERIFY_LEAN_BATCH === "1";
  if (bundled && (!supplied || supplied.includes(delimiter))) throw Error("Expected one Lean build directory");
  const entry = bundled ? resolve(supplied, file) : join("differential", file);
  const temp = supplied ? null : mkdtempSync(join(tmpdir(), "ts-verify-lean-"));
  try {
    const path = supplied ? supplied.split(delimiter).map(p => resolve(p)).join(delimiter) : temp;
    function lean(...options) {
      return run("lean", ["-j1", "-M1300", "-DwarningAsError=true", ...options],
        { ...process.env, LEAN_PATH: path }, options[0] === "--run" ? input : "");
    }
    const seen = new Set(["Std", "Lean", "Init"]);
    function dependencies(source) {
      const code = readFileSync(join(proofs, source), "utf8");
      for (const [, name] of code.matchAll(/^import (\w+)\r?$/gm)) {
        if (seen.has(name)) continue;
        seen.add(name);
        dependencies(name + ".lean");
        lean("-o", join(temp, name + ".olean"), name + ".lean");
      }
    }
    if (temp) dependencies(entry);
    const result = lean("--run", entry, ...args).trimEnd();
    if (!result) throw Error(file + " produced no observations");
    return result.split(/\r?\n/);
  } finally {
    if (temp) rmSync(temp, { recursive: true, force: true });
  }
}

export function compare(actual, modeled, title) {
  if (!actual.length || actual.length !== modeled.length) {
    throw Error(title + " count mismatch. Node " + actual.length + ", Lean " + modeled.length);
  }
  for (let i = 0; i < actual.length; i++) {
    if (actual[i] !== modeled[i]) throw Error("Lean " + modeled[i] + "\nNode " + actual[i]);
  }
  console.log("Node " + process.version + " and Lean agreed on " + actual.length + " " + title + ".");
}
