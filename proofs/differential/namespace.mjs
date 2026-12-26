import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Each file is a controlled fixture with one expression per return. A
// private closure is captured in its own IIFE before the call returns.
// The verifier always gets the exact emitted code, without these hooks.
const money = ["Money.add", "Money.twice", "main"];
const cases = [
  ["money", money, {}],
  ["moneyMerge", money, {}],
  ["nestedMerge", ["Shop.Money.add", "Shop.Money.twice", "main"], {}],
  ["classMerge", money, {}],
  ["forwardMerge", ["Store.use", "Store.Price.twice", "Store.plus", "main"], {}],
  ["classMergeFault", ["Rates.Discount.applyTo", "Rates.Discount.rounded", "main"],
    { "Rates.Discount.applyTo": [0n] }],
  ["nested", ["Billing.discount", "Billing.US.fee", "Billing.EU.fee", "Billing.total", "invoice"], {}],
  ["dotted", ["Billing.Price.Cents.multiply", "amount"], {}],
  ["privateFault", ["Ledger.hidden", "Ledger.sum", "main"], { "Ledger.hidden": [0n, 1n] }],
  ["mainFault", ["Scale.twice", "main"], { main: [] }],
  ["gridFault", ["Algebra.pair", "compare"], { compare: [2n, 3n] }],
  ["manyFaults", money, { "Money.add": [0n, 0n], main: [] }],
];

const values = [0n, 1n, 2n, 3n, -1n, -7n, 2n ** 89n + 1n, -(2n ** 140n + 73n)];
function inputs(n) {
  if (!n) return [[]];
  const tail = inputs(n - 1);
  return values.flatMap(x => tail.map(xs => [x, ...xs]));
}

async function capture(js) {
  const hooks = js.replace(/(function|static) (\w+)\(([^)]*)\)\s*\{([^{}]*)\}/g, (source, kind, name, args, body) => {
    // Capture a static method while the class is evaluated. Its body and
    // the postcondition are not invoked until all initializers finish.
    const ref = kind === "static" ? "this." + name : name;
    const attach = code => source + "\n" + (kind === "static" ? "static { " + code + " }" : code) + "\n";
    if (!name.endsWith("_ensures")) return attach("__body.push(" + ref + ");");
    const params = args.split(",").map(s => s.trim());
    const result = params.pop();
    const parts = body.trim().match(/^return (\w+) === (.+);$/);
    if (!parts || parts[1] !== result) throw Error("unsupported controlled postcondition " + source);
    return attach("__checks.push([" + ref + ", (" + params.join(",") + ") => " + parts[2] + "]);");
  });
  const instrumented = "export const __body = [], __checks = [];\n" + hooks;
  return import("data:text/javascript;base64," + Buffer.from(instrumented).toString("base64"));
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-namespace-"));
try {
  const empty = join(dir, "empty");
  mkdirSync(empty);
  const stems = cases.map(([file]) => {
    const stem = join(dir, file);
    copyFileSync(new URL("../namespace/" + file + ".ts", import.meta.url), stem + ".ts");
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noResolve", "--noEmitOnError", "--removeComments",
    "--target", "esnext", "--module", "esnext", "--moduleDetection", "force", "--typeRoots", empty,
    ...stems.map(stem => stem + ".ts")]);
  const modeled = runLean("NamespaceCases.lean", stems);
  let line = 0, calls = 0, tasks = 0, replays = 0;
  function check(actual) {
    if (modeled[line] !== actual)
      throw Error("Namespace disagreement on line " + line + ", Lean " + modeled[line] + ", Node " + actual);
    line++;
  }
  for (const [i, stem] of stems.entries()) {
    const [file, names, failures] = cases[i];
    const { __body, __checks, main } = await capture(readFileSync(stem + ".js", "utf8"));
    if (__body.length !== names.length || __checks.length !== names.length)
      throw Error("wrong declaration count in " + file);
    check("module " + names.join(",") + " " + (main ? main() : "-"));
    for (const [j, name] of names.entries()) {
      const body = __body[j];
      const [ensures, expected] = __checks[j];
      if (body.name !== name.split(".").at(-1) || ensures.name !== body.name + "_ensures" ||
          ensures.length !== body.length + 1 || expected.length !== body.length)
        throw Error("mismatched contract in " + file + " for " + name);
      const observe = xs => {
        const got = body(...xs), want = expected(...xs), valid = ensures(...xs, got);
        if (valid !== (got === want)) throw Error("postcondition disagreement in " + file);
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
      tasks++;
      for (const xs of inputs(body.length)) {
        const trace = observe(xs);
        if (!Object.hasOwn(failures, name) && trace.endsWith(":false"))
          throw Error("false verification of " + name + " on " + xs);
        check(trace);
      }
    }
  }
  if (modeled.length !== line) throw Error("unexpected number of traces");
  console.log("Node " + process.version + " and Lean agreed on " + calls +
    " namespace calls across " + tasks + " functions, including " + replays + " counterexample replays.");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
