import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Two routes reach the very same native module namespace object.
// bundle.js has no declarations of its own and is also an entry point.
const library = ["amounts.ts.Money.add", "amounts.ts.Money.twice", "amounts.ts.fee", "tools.ts.Rates.bump"];
const cases = [
  {
    stems: ["amounts", "tools", "bundle", "shop"], routes: [["charge", 1], ["main", 0]],
    names: [...library, "shop.ts.charge", "shop.ts.main"], failures: {},
  },
  {
    stems: ["adjustments", "taxes", "invoice"], routes: [["total", 1]],
    names: ["adjustments.ts.offset", "adjustments.ts.adjust", "invoice.ts.total"],
    failures: { "adjustments.ts.offset": [0n], "invoice.ts.total": [0n] },
  },
  {
    stems: ["amounts", "tools", "bundle"], names: library, failures: {},
    routes: [["tools.money.Money.twice", 1], ["tools.money.Money.add", 2],
      ["tools.Rates.bump", 1], ["price.fee", 1], ["tools.money.fee", 1]],
    same: [["price", "tools.money"], ["price.fee", "tools.money.fee"],
      ["price.Money", "tools.money.Money"]],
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
  const hook = "export const __record = { bodies: [], tests: [] };\n";
  return hook + js.replace(/(function|static) (\w+)\(([^)]*)\)\s*\{([^{}]*)\}/g,
    (code, kind, name, raw, body) => {
      const ref = kind === "static" ? "this." + name : name;
      const attach = stmt => code + "\n" + (kind === "static" ? "static { " + stmt + " }" : stmt) + "\n";
      if (!name.endsWith("_ensures")) return attach("__record.bodies.push(" + ref + ");");
      const params = raw.split(",").map(s => s.trim());
      const result = params.pop();
      const parts = body.trim().match(/^return (\w+) === (.+);$/);
      if (!parts || parts[1] !== result) throw Error("unrecognized contract in " + file);
      return attach("__record.tests.push([" + ref + ", (" + params.join(",") + ") => " + parts[2] + "]);");
    });
}

function resolve(api, path) {
  let owner, value = api;
  for (const name of path.split(".")) {
    if (!Object.hasOwn(value, name)) throw Error("missing own property in " + path);
    owner = value;
    value = owner[name];
  }
  return { owner, value };
}

function invoke(api, path, args) {
  const { owner, value } = resolve(api, path);
  if (typeof value !== "function" || value.length !== args.length) throw Error("wrong entry arity " + path);
  return Reflect.apply(value, owner, args);
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-namespace-project-"));
try {
  const empty = join(dir, "types");
  const copies = join(dir, "copies");
  mkdirSync(empty);
  mkdirSync(copies);
  writeFileSync(join(dir, "package.json"), '{"type":"module"}');
  const modules = new Set(cases.flatMap(c => c.stems));
  for (const file of modules) {
    copyFileSync(new URL("../namespace/project/" + file + ".ts", import.meta.url), join(dir, file + ".ts"));
  }
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--removeComments", "--target", "esnext",
    "--module", "esnext", "--moduleResolution", "bundler", "--moduleDetection", "force",
    "--verbatimModuleSyntax", "--typeRoots", empty, ...cases.map(c => join(dir, c.stems.at(-1) + ".ts"))]);
  const manifests = cases.map(({ stems, routes, same = [] }) => {
    const manifest = join(dir, stems.at(-1) + ".inputs");
    const schedule = routes.flatMap(([route, n]) => inputs(n).map(xs => route + ":" + xs.join(",")));
    schedule.push(...same.map(([left, right]) => left + ":=" + right));
    writeFileSync(manifest, stems.map(file => join(dir, file)).join("\n"));
    writeFileSync(manifest + ".calls", schedule.join("\n"));
    return manifest;
  });
  const modeled = runLean("NamespaceExportCases.lean", manifests);
  for (const file of modules) {
    const js = readFileSync(join(dir, file + ".js"), "utf8");
    writeFileSync(join(copies, file + ".js"), instrument(file, js));
  }
  let line = 0, calls = 0, replays = 0, tasks = 0, identities = 0;
  function check(actual) {
    if (modeled[line] !== actual)
      throw Error("ES module disagreement on line " + line + ", Lean " + modeled[line] + ", Node " + actual);
    line++;
  }
  for (const { stems, routes, same = [], names, failures } of cases) {
    const entry = stems.at(-1) + ".js";
    const api = await import(pathToFileURL(join(dir, entry)));
    const copy = await import(pathToFileURL(join(copies, entry)));
    check("modules " + stems.join(",") + " " + (Object.hasOwn(api, "main") ? api.main() : "-"));
    for (const [route, n] of routes) {
      for (const args of inputs(n)) {
        const actual = invoke(api, route, args);
        if (actual !== invoke(copy, route, args)) throw Error("instrumentation changed entry result");
        check("entry " + actual);
        calls++;
      }
    }
    for (const [left, right] of same) {
      if (resolve(api, left).value !== resolve(api, right).value) throw Error("duplicated module export");
      check("same true");
      identities++;
    }
    let index = 0;
    for (const file of stems) {
      const { __record: { bodies, tests } } = await import(pathToFileURL(join(copies, file + ".js")));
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
  console.log("Node " + process.version + " and Lean agreed on " + (calls + identities) +
    " ES module observations across " + tasks + " checked functions, including " + replays +
    " counterexample replays and " + identities + " shared exports.");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
