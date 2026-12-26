import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { promiseHooks } from "node:v8";
import { compare, runLean } from "./runner.mjs";
import { compile, inputs } from "./iteration-observer.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

const programs = [
  [`export function deferredSettled(x: bigint): Promise<PromiseSettledResult<bigint>[]> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    const out = Promise.allSettled([first.promise, second.promise]);
    second.reject(x + 1n);
    first.resolve(x - 1n);
    second.resolve(42n);
    first.reject(0n);
    return out;
}

function deferredSettled_ensures(x: bigint, result: PromiseSettledResult<bigint>[]): boolean {
    return result[0].status === "fulfilled" && result[0].value === x - 1n &&
        result[1].status === "rejected" && result[1].reason === x + 1n;
}`, "deferredSettled"],
  [`export function deferredAny(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    const out = Promise.any([first.promise, second.promise]);
    if (x < 0n) {
        second.reject(x);
    } else {
        second.resolve(x + 1n);
    }
    first.resolve(1n + x);
    second.resolve(42n);
    return out;
}

function deferredAny_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}`, "deferredAny"],
  [`export function deferredRejects(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    const out = Promise.any([first.promise, second.promise]);
    second.reject(x + 1n);
    first.reject(x - 1n);
    first.resolve(0n);
    return out;
}

function deferredRejects_rejects(x: bigint, error: AggregateError): boolean {
    return error.errors[0] === x - 1n && error.errors[1] === x + 1n;
}`, "deferredRejects"],
  [`export function deferredBroken(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    const out = Promise.any([first.promise, second.promise]);
    second.resolve(x + 1n);
    first.resolve(x - 1n);
    return out;
}

function deferredBroken_ensures(x: bigint, result: bigint): boolean {
    return result === x - 1n;
}`, "deferredBroken"],
  [`export function deferredPending(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    const out = Promise.any([first.promise, second.promise]);
    first.reject(x);
    first.resolve(x);
    return out;
}

function deferredPending_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}`, "deferredPending"],
  [`export function deferredEarly(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    second.resolve(x + 1n);
    first.resolve(x - 1n);
    const out = Promise.any([first.promise, second.promise]);
    return out;
}

function deferredEarly_ensures(x: bigint, result: bigint): boolean {
    return result === x - 1n;
}`, "deferredEarly"],
  [`export function deferredMixed(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    second.resolve(x + 1n);
    const out = Promise.any([first.promise, second.promise]);
    first.resolve(x - 1n);
    return out;
}

function deferredMixed_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}`, "deferredMixed"],
  [`export function deferredEarlyBroken(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    second.resolve(x + 1n);
    first.resolve(x - 1n);
    const out = Promise.any([first.promise, second.promise]);
    return out;
}

function deferredEarlyBroken_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}`, "deferredEarlyBroken"],
];

function fixture(name, method, early, late, post, rejects = false) {
  const type = method === "all" ? "bigint[]" : "bigint";
  const result = rejects ? "error: bigint" : "result: " + type;
  const register = "const out = Promise." + method + "([first.promise, second.promise]);";
  const body = [...early, register, ...late].map(line => "    " + line).join("\n");
  const suffix = rejects ? "_rejects" : "_ensures";
  programs.push([`export function ${name}(x: bigint): Promise<${type}> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
${body}
    return out;
}

function ${name}${suffix}(x: bigint, ${result}): boolean {
    return ${post};
}`, name]);
}
const leftValue = "first.resolve(x - 1n);";
const rightValue = "second.resolve(x + 1n);";
const rightError = "second.reject(x + 1n);";
const expectValues = "result[0] === x - 1n && result[1] === x + 1n";
const expectReject = "error === x + 1n";
fixture("deferredRace", "race", [rightError, leftValue], ["first.reject(0n);"], "result === x - 1n");
fixture("deferredRaceReject", "race", [rightError], [leftValue], expectReject, true);
fixture("deferredRaceBroken", "race", [rightError], [leftValue], "result === x - 1n");
fixture("deferredAll", "all", [rightValue], [leftValue, "second.reject(x);"], expectValues);
fixture("deferredAllReject", "all", [], [rightError, "second.resolve(0n);"], expectReject, true);
fixture("deferredAllBroken", "all", [rightValue], [leftValue], "result[0] === x + 1n && result[1] === x - 1n");
fixture("deferredAllPending", "all", [rightValue], ["second.reject(x);"], expectValues);

// Cross both firing orders with all four combinations of outcomes.
// Repeat each request in the opposite direction to exercise the shared
// already-resolved cell, then include partially and wholly idle queues.
for (const name of ["deferredSettled", "deferredAny", "deferredAll", "deferredRace"]) {
  const [template] = programs.find(([, fixture]) => fixture === name);
  const init = template.split("    const second = ")[0] + "    const second = Promise.withResolvers<bigint>();\n";
  const register = template.split("\n").find(line => line.includes("const out = "));
  const tail = "    return out;\n}\n\n" + template.split("\n}\n\n")[1];
  for (const left of ["resolve", "reject"]) {
    for (const right of ["resolve", "reject"]) {
      for (const reverse of [false, true]) {
        const commands = [
          "    first." + left + "(x - 1n);",
          "    second." + right + "(x + 1n);"
        ];
        if (reverse) commands.reverse();
        const repeated = commands.map(line => line.replace(/resolve|reject/,
          match => match === "resolve" ? "reject" : "resolve"));
        // The reaction queue follows registration order for previously
        // settled inputs, and settlement order for pending inputs.
        for (const prior of [0, 1, 2]) {
          const lines = [...commands, ...repeated];
          lines.splice(prior, 0, register);
          programs.push([init + lines.join("\n") + "\n" + tail, undefined, name]);
        }
      }
    }
  }
  for (const call of ["", "    " + rightValue + "\n", "    " + rightError + "\n"]) {
    programs.push([init + register + "\n" + call + tail, undefined, name]);
  }
}

function property(obj, key, enumerable = true, configurable = true) {
  const d = Object.getOwnPropertyDescriptor(obj, key);
  if (!d || d.enumerable !== enumerable || d.configurable !== configurable || !d.writable) {
    throw Error("Unexpected descriptor " + key);
  }
  return d.value;
}
function pair(array) {
  if (!Array.isArray(array) || property(array, "length", false, false) !== 2) throw Error("Expected pair");
  return [property(array, 0), property(array, 1)];
}
function bigint(x) {
  if (typeof x !== "bigint") throw Error("Expected bigint");
  return x;
}
function snapshot(item) {
  const status = property(item, "status");
  if (status === "fulfilled" && !Object.hasOwn(item, "reason")) {
    return "F(" + bigint(property(item, "value")) + ")";
  }
  if (status === "rejected" && !Object.hasOwn(item, "value")) {
    return "R(" + bigint(property(item, "reason")) + ")";
  }
  throw Error("Invalid snapshot");
}
function answer(completion) {
  if (!completion) return "pending";
  const { failed, value } = completion;
  if (failed) {
    if (typeof value === "bigint") return "reject(" + value + ")";
    if (!(value instanceof AggregateError)) throw Error("Expected AggregateError");
    return "errors(" + pair(property(value, "errors", false)).map(bigint).join(",") + ")";
  }
  if (!Array.isArray(value)) return "winner(" + bigint(value) + ")";
  const items = pair(value);
  if (typeof items[0] === "bigint") return "values(" + items.map(bigint).join(",") + ")";
  if (items[0] === items[1]) throw Error("Snapshot identity was reused");
  return "snapshots(" + items.map(snapshot).join(",") + ")";
}

// Promise hooks expose the reaction job belonging to each input. No
// observation handler or marker is injected between registration and
// the two queued jobs. A single macrotask drains this closed job queue.
async function observe(use, check, rejects, x) {
  const created = [], parentOf = new Map(), settled = new Set();
  const requests = [], reactions = [], phases = [];
  let collecting = true;
  let target, completion;
  const stop = promiseHooks.createHook({
    init(p, parent) {
      if (!collecting) return;
      created.push(p);
      if (parent) parentOf.set(p, parent);
    },
    settled(p) {
      settled.add(p);
      if (collecting && p === created[0]) requests.push("L");
      if (collecting && p === created[1]) requests.push("R");
    },
    after(p) {
      const parent = parentOf.get(p);
      if (parent !== created[0] && parent !== created[1]) return;
      reactions.push(parent === created[0] ? "L" : "R");
      phases.push(settled.has(target) ? "S" : "P");
    }
  });
  try {
    target = use(x);
    collecting = false;
    if (created.length !== 5 || created[2] !== target || parentOf.get(created[3]) !== created[0]
      || parentOf.get(created[4]) !== created[1]) throw Error("Unexpected promise registration");
    phases.push(settled.has(target) ? "S" : "P");
    target.then(value => { completion = { value, failed: false }; },
      value => { completion = { value, failed: true }; });
    await new Promise(resolve => setImmediate(resolve));
    if (settled.has(target) !== Boolean(completion)) throw Error("Missing delivery");
    if (requests.length !== reactions.length) throw Error("Missing reaction");
  } finally {
    stop();
  }
  const ok = Boolean(completion && completion.failed === rejects && check(x, completion.value));
  return [requests.join("") || "-", reactions.join("") || "-", phases.join(""), answer(completion), ok];
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-deferred-"));
try {
  const files = compile(dir, programs);
  const modeled = runLean("PromiseDeferredCases.lean", files);
  const actual = [];
  for (const [i, stem] of files.entries()) {
    const js = readFileSync(stem + ".js", "utf8");
    const name = programs[i][1] ?? programs[i][2];
    const rejects = js.includes("function " + name + "_rejects(");
    const post = name + (rejects ? "_rejects" : "_ensures");
    writeFileSync(stem + ".mjs", js + "\nexport { " + name + " as use, " + post + " as check };\n");
    const { use, check } = await import(pathToFileURL(stem + ".mjs"));
    for (const x of inputs) actual.push([i, x, ...await observe(use, check, rejects, x)].join(" "));
  }
  compare(actual, modeled, "deferred Promise combinators, ordering, snapshots, aggregate errors and pending states");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
