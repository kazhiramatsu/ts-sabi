import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

const deno = process.argv.length === 3 && process.argv[2] === "--deno";
if (!deno && process.argv.length !== 2) throw Error("The only optional argument is --deno.");

// Only these fixed literals and edits are compiled. Checked-in TS files
// serve as drift checks and are never executed from their paths.
const basic = `export function use(x: bigint): bigint {
    let log = 0n;
    function onClass(value: Function, context: ClassDecoratorContext) {
        context.addInitializer(function () { log = log * 10n + 1n; });
    }
    function onMethod(value: (this: Box) => bigint, context: ClassMethodDecoratorContext<Box, (this: Box) => bigint>) {
        context.addInitializer(function () { log = log * 10n + 2n; });
        return function (this: Box) { return value.call(this) + 1n; };
    }
    function onSlot(value: ClassAccessorDecoratorTarget<Box, bigint>, context: ClassAccessorDecoratorContext<Box, bigint>) {
        context.addInitializer(function () { log = log * 10n + 3n; });
        return {
            init(v: bigint) { return v * 2n; },
            get(this: Box) { return value.get.call(this) + 3n; },
            set(this: Box, v: bigint) { value.set.call(this, v + 4n); }
        };
    }
    @onClass
    class Box {
        @onMethod
        read(): bigint { return this.amount; }
        @onSlot
        accessor amount = x;
    }
    const box = new Box();
    box.amount = box.read();
    return box.read() + log;
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === x * 2n + 135n;
}`;
const stacked = `export function use(x: bigint): bigint {
    let log = 0n;
    function onClass(value: Function, context: ClassDecoratorContext) {
        context.addInitializer(function () { log = log * 10n + 1n; });
    }
    function afterClass(value: Function, context: ClassDecoratorContext) {
        context.addInitializer(function () { log = log * 10n + 4n; });
    }
    function onMethod(value: (this: Box) => bigint, context: ClassMethodDecoratorContext<Box, (this: Box) => bigint>) {
        context.addInitializer(function () { log = log * 10n + 2n; });
        return function (this: Box) { return value.call(this) + 1n; };
    }
    function afterMethod(value: (this: Box) => bigint, context: ClassMethodDecoratorContext<Box, (this: Box) => bigint>) {
        context.addInitializer(function () { log = log * 10n + 5n; });
        return function (this: Box) { return value.call(this) + 2n; };
    }
    function onSlot(value: ClassAccessorDecoratorTarget<Box, bigint>, context: ClassAccessorDecoratorContext<Box, bigint>) {
        context.addInitializer(function () { log = log * 10n + 3n; });
        return {
            init(v: bigint) { return v * 2n; },
            get(this: Box) { return value.get.call(this) + 3n; },
            set(this: Box, v: bigint) { value.set.call(this, v + 4n); }
        };
    }
    function afterSlot(value: ClassAccessorDecoratorTarget<Box, bigint>, context: ClassAccessorDecoratorContext<Box, bigint>) {
        context.addInitializer(function () { log = log * 10n + 6n; });
        return {
            init(v: bigint) { return v + 5n; },
            get(this: Box) { return value.get.call(this) + 7n; },
            set(this: Box, v: bigint) { value.set.call(this, v * 3n); }
        };
    }
    @onClass
    @afterClass
    class Box {
        @onMethod
        @afterMethod
        read(): bigint { return this.amount; }
        @onSlot
        @afterSlot
        accessor amount = x;
    }
    const box = new Box();
    box.amount = box.read();
    return box.read() + log;
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === x * 6n + 415342n;
}`;

function vary(from, to, result) {
  if (!basic.includes(from)) throw Error("Unmatched fixture edit");
  return basic.replace(from, to).replace("x * 2n + 135n", result);
}

const programs = [
  [basic, "basic"],
  [stacked, "stacked"],
  [basic.replace("x * 2n + 135n", "x + 135n"), "broken"],
  [vary("return v * 2n;", "return v * v;", "x * x + 135n")],
  [vary("return v * 2n;", "return -v;", "135n - x")],
  [vary("v + 4n", "v * v", "4n * x * x + 16n * x + 143n")],
  [vary("v + 4n", "x - v", "123n - x")],
  [vary("v + 4n", "v + x", "x * 3n + 131n")],
  [vary("value.call(this) + 1n", "value.call(this) + x", "x * 4n + 133n")],
  [vary("value.call(this) + 1n", "value.call(this) + -x", "133n")],
  [vary("this) + 3n", "this) + x * x", "2n * x * x + 2n * x + 129n")],
  [vary("log * 10n + 1n", "log + x", "102n * x + 35n")],
  [vary("log * 10n + 2n", "log + x", "12n * x + 25n")],
  [vary("log * 10n + 3n", "log * x", "14n * x + 12n")],
  [vary("log * 10n + 3n", "-log", "x * 2n")],
  [vary("v + 4n", "-v", "x * 2n + 135n")],
];

function compile(dir) {
  const inputs = programs.map(([text, fixture], i) => {
    const source = text + "\n";
    if (fixture && readFileSync(new URL("../decorators/" + fixture + ".ts", import.meta.url), "utf8") !== source) {
      throw Error("Unexpected decorator fixture " + fixture);
    }
    const stem = join(dir, "decorator-" + i);
    writeFileSync(stem + ".ts", source);
    return stem;
  });
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  for (const target of ["esnext", "es2022"]) {
    run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", target,
      "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
      "--typeRoots", typeRoots, "--outDir", target === "esnext" ? dir : join(dir, target),
      ...inputs.map(path => path + ".ts")]);
  }
  return inputs;
}

const observer = `
let __events;
let __instance;
let __constructor;
function __decorator(id, kind, context, value) {
  const key = kind === "class" ? "Box" : kind === "method" ? "read" : "amount";
  if (context.kind !== kind || context.name !== key || typeof context.addInitializer !== "function") {
    throw Error("Decorator context mismatch");
  }
  if (kind === "class") {
    __constructor = value;
  } else if (context.static || context.private) {
    throw Error("Only public instance members are expected");
  }
  __events.push("D" + id);
}
function __owner(self) {
  if (Object.getPrototypeOf(self) !== __constructor.prototype) throw Error("Incorrect member receiver");
  if (__instance && self !== __instance) throw Error("Instance changed");
  __instance = self;
}
function __extra(id, kind, self, value) {
  if (kind === "class") {
    if (self !== value) throw Error("Incorrect class receiver");
  } else {
    __owner(self);
  }
  __events.push("E" + id);
}
function __step(tag, id, self, value) {
  __owner(self);
  __events.push(tag + id + "(" + value + ")");
  return value;
}
export function observed(x) {
  __events = [];
  __instance = __constructor = undefined;
  const y = use(x);
  const desc = Object.getOwnPropertyDescriptor(__constructor.prototype, "amount");
  if (desc.enumerable || !desc.configurable || typeof desc.get !== "function" ||
      typeof desc.set !== "function" || Object.hasOwn(__instance, "amount")) {
    throw Error("Incorrect auto-accessor descriptor");
  }
  return [y, __events.join("/")];
}
`;

function instrument(js) {
  // The second copy checks the context, receiver and actual arguments.
  // Calls are sampled after delegation for additive getter/method
  // wrappers and before delegation for setters.
  let count = 0;
  const copy = js.replace(/function (\w+)\(value, context\) \{[\s\S]+?\n    \}/g, (body, name) => {
    const key = JSON.stringify(name);
    count++;
    const kind = name.endsWith("Class") ? "class" : name.endsWith("Slot") ? "accessor" : "method";
    const tag = JSON.stringify(kind);
    return body.replace("context.addInitializer(function () {", [
      "__decorator(" + key + ", " + tag + ", context, value);",
      "context.addInitializer(function () { __extra(" + key + ", " + tag + ", this, value);",
    ].join("\n"))
      .replace("init(v) {", "init(v) { __step('I', " + key + ", this, v);")
      .replace("value.get.call(this)", "__step('G', " + key + ", this, value.get.call(this))")
      .replace("set(v) {", "set(v) { __step('S', " + key + ", this, v);")
      .replace("value.call(this)", "__step('M', " + key + ", this, value.call(this))");
  });
  if (count !== 3 && count !== 6) throw Error("Incorrect instrumentation count");
  return copy + observer;
}

const large = 2n ** 128n + 1n;
const inputs = [-large, -5n, -2n, 0n, 1n, 3n, 5n, large];
const expose = "\nexport { use_ensures };\n";

function collect(modules, inputs) {
  const rows = [];
  for (const [i, [{ use, use_ensures }, { observed }]] of modules.entries()) {
    for (const x of inputs) {
      const value = use(x);
      const [result, trace] = observed(x);
      if (value !== result || typeof result !== "bigint") throw Error("Instrumented result differs");
      rows.push([i, x, value, use_ensures(x, value), trace].join(" "));
    }
  }
  return rows;
}

async function downlevel(dir, files) {
  const modules = [];
  for (const [i, stem] of files.entries()) {
    const js = readFileSync(join(dir, "es2022", "decorator-" + i + ".js"), "utf8");
    if (!js.includes("__esDecorate(")) throw Error("Expected downlevel transform");
    writeFileSync(stem + ".mjs", js + expose);
    writeFileSync(stem + "-trace.mjs", instrument(js));
    modules.push([await import(pathToFileURL(stem + ".mjs")), await import(pathToFileURL(stem + "-trace.mjs"))]);
  }
  return collect(modules, inputs);
}

function denoRows(dir, files) {
  const imports = [];
  const modules = [];
  for (const [i, stem] of files.entries()) {
    const js = readFileSync(stem + ".js", "utf8");
    if (!js.includes("@onClass")) throw Error("Expected preserved decorators");
    // Request the Deno TypeScript transform for unchanged ESNext syntax.
    writeFileSync(stem + "-emitted.ts", js + expose);
    writeFileSync(stem + "-trace.ts", instrument(js));
    imports.push("import * as raw" + i + " from './decorator-" + i + "-emitted.ts';");
    imports.push("import * as traced" + i + " from './decorator-" + i + "-trace.ts';");
    modules.push("[raw" + i + ",traced" + i + "]");
  }
  const script = join(dir, "check.mjs");
  const values = inputs.map(x => x + "n");
  writeFileSync(script, imports.join("\n") + "\n" + collect.toString() +
    "\nfor (const row of collect([" + modules + "], [" + values + "])) console.log(row);\n");
  return run("deno", ["run", "--no-config", "--no-npm", "--cached-only", script]).trim().split(/\r?\n/);
}

function diagnose(rows, predictions) {
  if (predictions.length !== 4 * rows.length) throw Error("Deno comparison count mismatch");
  const report = {
    deno: run("deno", ["--version"]).split(/\r?\n/)[0],
    total: rows.length,
    matching: 0,
    earlyAccessorExtras: 0,
    reversedInit: 0,
    changedResults: 0,
    differences: [],
    unexpected: [],
  };
  const labels = ["match", "early-accessor-extras", "reversed-init", "early-accessor-extras+reversed-init"];
  for (const [i, row] of rows.entries()) {
    const options = predictions.slice(4 * i, 4 * i + 4);
    const index = options.indexOf(row);
    const [fixture, x, expected] = options[0].split(" ");
    const actual = row.split(" ")[2];
    if (index === 0) report.matching++;
    else if (index > 0) {
      if (index & 1) report.earlyAccessorExtras++;
      if (index & 2) report.reversedInit++;
      if (expected !== actual) report.changedResults++;
      report.differences.push({ fixture: +fixture, x, kind: labels[index], expected, actual });
    }
    else report.unexpected.push({ fixture: +fixture, x, expected: options[0], actual: row });
  }
  console.log(JSON.stringify(report));
  if (report.unexpected.length) throw Error("Unexpected decorator transform difference");
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-decorators-"));
try {
  const files = compile(dir);
  const results = runLean("DecoratorCases.lean", deno ? ["--diagnose", ...files] : files);
  const modeled = deno ? results.filter((_, i) => i % 4 === 0) : results;
  const actual = await downlevel(dir, files);
  compare(actual, modeled, "decorator results, private-slot values, receiver checks and initializer order");
  if (deno) diagnose(denoRows(dir, files), results);
} finally {
  rmSync(dir, { recursive: true, force: true });
}
