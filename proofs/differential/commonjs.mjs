import { copyFileSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Each route is relative to the uninstrumented module.exports object.
// The empty route denotes a directly exported function. A null arity is
// a deliberate check that an unexported lexical name stays inaccessible.
const cases = [
  ["money", "Money", [["add", 2], ["main", 0], ["add_ensures", null]]],
  ["answer", "answer", [["", 0], ["answer", null]]],
  ["member", "Money.twice", [["", 1], ["add", null]]],
  ["subpath", "Billing.Price", [["Cents.multiply", 3], ["multiply", null]]],
  ["classApi", "Money", [["add", 2], ["twice", 1], ["twice_ensures", null]]],
  ["hiddenFault", "Ledger", [["sum", 1], ["main", 0], ["hidden", null]]],
  ["tripleFault", "triple", [["", 1], ["triple_ensures", null]]],
];
const values = [0n, 1n, 2n, 3n, -1n, -7n, 2n ** 89n + 1n, -(2n ** 140n + 73n)];
function inputs(n) {
  if (!n) return [[]];
  const tail = inputs(n - 1);
  return values.flatMap(x => tail.map(xs => [x, ...xs]));
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-commonjs-"));
try {
  const empty = join(dir, "types");
  mkdirSync(empty);
  writeFileSync(join(dir, "package.json"), '{"type":"commonjs"}');
  const require = createRequire(import.meta.url);
  const stems = cases.map(([file]) => {
    const stem = join(dir, file);
    copyFileSync(new URL("../commonjs/" + file + ".ts", import.meta.url), stem + ".ts");
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noResolve", "--noEmitOnError", "--removeComments",
    "--target", "esnext", "--module", "commonjs", "--moduleDetection", "force", "--typeRoots", empty,
    ...stems.map(stem => stem + ".ts")]);

  const expected = [];
  let calls = 0, hidden = 0;
  for (const [i, stem] of stems.entries()) {
    const [file, path, routes] = cases[i];
    const api = require(stem + ".js");
    const main = routes.find(([name, arity]) => arity === 0 && (name === "" || name === "main"));
    expected.push(path + " " + (main ? (main[0] === "" ? api() : api.main()) : "-"));
    const schedule = [];
    for (const [route, arity] of routes) {
      let parent, callee = api;
      for (const member of route ? route.split(".") : []) {
        parent = callee;
        callee = Object.hasOwn(parent, member) ? parent[member] : undefined;
      }
      if (arity === null) {
        if (callee !== undefined) throw Error("exposed private binding in " + file + " " + route);
        expected.push("-");
        schedule.push(route + ":");
        hidden++;
        continue;
      }
      if (typeof callee !== "function" || callee.length !== arity)
        throw Error("unexpected export in " + file + " " + route);
      for (const args of inputs(arity)) {
        schedule.push(route + ":" + args.join(","));
        expected.push(String(Reflect.apply(callee, parent, args)));
        calls++;
      }
    }
    writeFileSync(stem + ".calls", schedule.join("\n"));
  }
  const modeled = runLean("NamespaceAssignmentCases.lean", stems);
  if (modeled.length !== expected.length) throw Error("unexpected number of CommonJS observations");
  for (const [i, line] of expected.entries()) {
    if (line !== modeled[i]) throw Error("CommonJS disagreement on line " + i +
      ", Lean " + modeled[i] + ", Node " + line);
  }
  console.log("Node " + process.version + " and Lean agreed on " + (calls + hidden) +
    " CommonJS observations across " + cases.length + " modules, including " + hidden + " private lookups.");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
