import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// The first project imports amounts both directly and through double.
// Both app and amounts declare an unrelated namespace named Money.
const cases = [
  {
    stems: ["amounts", "double", "app"], route: "charge",
    names: ["amounts.ts.Money.add", "double.ts.twice", "app.ts.Money.increment",
      "app.ts.Money.charge", "app.ts.Money.main"],
    failures: {},
  },
  {
    stems: ["rates", "bill"], route: "",
    names: ["rates.ts.Billing.Tax.offset", "rates.ts.Billing.Tax.adjust", "bill.ts.bill"],
    failures: { "rates.ts.Billing.Tax.offset": [0n], "bill.ts.bill": [0n] },
  },
];
const values = [0n, 1n, 2n, 3n, -1n, -7n, 2n ** 89n + 1n, -(2n ** 140n + 73n)];
function inputs(n) {
  if (!n) return [[]];
  const tail = inputs(n - 1);
  return values.flatMap(x => tail.map(xs => [x, ...xs]));
}

// Additional copies expose local closures for differential observation.
// Neither Lean nor the public entry probes use these instrumented files.
function instrument(file, js) {
  if (!js.startsWith('"use strict";')) throw Error("unrecognized header in " + file);
  const hook = 'const __record = require("./observations.cjs")[' + JSON.stringify(file) +
    '] = { bodies: [], tests: [] };';
  return js.replace('"use strict";', '"use strict";\n' + hook)
    .replace(/function (\w+)\(([^)]*)\)\s*\{([^{}]*)\}/g, (code, name, raw, body) => {
      if (!name.endsWith("_ensures")) return code + "\n__record.bodies.push(" + name + ");";
      const params = raw.split(",").map(s => s.trim());
      const result = params.pop();
      const parts = body.trim().match(/^return (\w+) === (.+);$/);
      if (!parts || parts[1] !== result) throw Error("unrecognized contract in " + file);
      return code + "\n__record.tests.push([" + name + ", (" + params.join(",") +
        ") => " + parts[2] + "]);";
    });
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-commonjs-project-"));
try {
  const empty = join(dir, "types");
  const copies = join(dir, "copies");
  mkdirSync(empty);
  mkdirSync(copies);
  writeFileSync(join(dir, "package.json"), '{"type":"commonjs"}');
  writeFileSync(join(copies, "observations.cjs"), "module.exports = Object.create(null);");
  const require = createRequire(import.meta.url);
  const modules = new Set(cases.flatMap(c => c.stems));
  for (const file of modules) {
    copyFileSync(new URL("../commonjs/project/" + file + ".ts", import.meta.url), join(dir, file + ".ts"));
  }
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--removeComments", "--target", "esnext",
    "--module", "commonjs", "--moduleDetection", "force", "--typeRoots", empty,
    ...cases.map(c => join(dir, c.stems.at(-1) + ".ts"))]);
  const manifests = cases.map(({ stems, route }) => {
    const manifest = join(dir, stems.at(-1) + ".inputs");
    writeFileSync(manifest, [route, ...stems.map(file => join(dir, file))].join("\n"));
    return manifest;
  });
  const modeled = runLean("NamespaceProjectCases.lean", manifests);
  for (const file of modules) {
    const js = readFileSync(join(dir, file + ".js"), "utf8");
    writeFileSync(join(copies, file + ".js"), instrument(file, js));
  }
  const captures = require(join(copies, "observations.cjs"));
  let line = 0, calls = 0, replays = 0, tasks = 0;
  function check(actual) {
    if (modeled[line] !== actual)
      throw Error("CommonJS project disagreement on line " + line + ", Lean " + modeled[line] + ", Node " + actual);
    line++;
  }
  for (const { stems, route, names, failures } of cases) {
    const entry = stems.at(-1) + ".js";
    const api = require(join(dir, entry));
    const copy = require(join(copies, entry));
    check("modules " + stems.join(",") + " " + (Object.hasOwn(api, "main") ? api.main() : "-"));
    for (const x of values) {
      const actual = route ? api[route](x) : api(x);
      const recorded = route ? copy[route](x) : copy(x);
      if (actual !== recorded) throw Error("instrumentation changed entry result");
      check("entry " + actual);
      calls++;
    }
    let index = 0;
    for (const file of stems) {
      const { bodies, tests } = captures[file];
      if (bodies.length !== tests.length) throw Error("missing contracts in " + file);
      for (const [i, body] of bodies.entries()) {
        const name = names[index++];
        const [post, expected] = tests[i];
        if (!name.startsWith(file + ".ts.") || name.split(".").at(-1) !== body.name ||
            post.name !== body.name + "_ensures" || body.length !== expected.length)
          throw Error("mismatched function in " + file);
        const observe = xs => {
          const got = body(...xs), want = expected(...xs), valid = post(...xs, got);
          if (valid !== (got === want)) throw Error("postcondition disagreement for " + name);
          calls++;
          return xs.join(",") + "->" + got + "=" + want + ":" + valid;
        };
        if (Object.hasOwn(failures, name)) {
          const replay = observe(failures[name]);
          if (!replay.endsWith(":false")) throw Error("spurious witness for " + name);
          check("bad " + name + " " + replay);
          replays++;
        } else {
          check("ok " + name);
        }
        for (const xs of inputs(body.length)) {
          const trace = observe(xs);
          if (trace.endsWith(":false") && !Object.hasOwn(failures, name)) throw Error("false proof for " + name);
          check(trace);
        }
        tasks++;
      }
    }
    if (index !== names.length) throw Error("missing module declaration");
  }
  if (line !== modeled.length) throw Error("unexpected trace count");
  console.log("Node " + process.version + " and Lean agreed on " + calls +
    " CommonJS project calls across " + tasks + " functions, including " + replays + " counterexample replays.");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
