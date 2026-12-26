import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { promiseHooks } from "node:v8";
import { compare, runLean } from "./runner.mjs";
import { compile, inputs } from "./iteration-observer.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

const programs = [];
const body = `    try {
        const y = yield await x;
        return y;
    } finally {
        yield x + 1n;
    }`;

function add(name, calls, claims, producer = body) {
  const assertion = claims.map(([status, value], i) => {
    const at = "result[" + i + "]";
    if (status === "R") return at + '.status === "rejected" && ' + at + ".reason === " + value;
    return at + '.status === "fulfilled" && ' + at + ".value.done === " + (status === "D") +
      " && " + at + ".value.value === " + value;
  }).join(" &&\n        ");
  const use = name ?? "use";
  programs.push([`async function* items(x: bigint): AsyncGenerator<bigint, bigint, bigint> {
${producer}
}

export function ${use}(x: bigint): Promise<IteratorResult<bigint, bigint>>[] {
    const it = items(x);
    return [${calls.map(c => "it." + c).join(", ")}];
}

function ${use}_responses(x: bigint, result: PromiseSettledResult<IteratorResult<bigint, bigint>>[]): boolean {
    return result.length === ${claims.length} &&
        ${assertion};
}`, name]);
}

const calls = ["next()", "return(x + 2n)", "next()", "throw(x + 3n)", "next()"];
const [first, cleanup, done, error, end] = [
  ["Y", "x"], ["Y", "x + 1n"], ["D", "x + 2n"], ["R", "x + 3n"], ["D", "undefined"]
];
add("queuedReturn", calls, [first, cleanup, done, error, end]);
add("queuedThrow", ["next()", "throw(x + 3n)", "next(x + 4n)", "return(x + 5n)"],
  [first, cleanup, error, ["D", "x + 5n"]]);
add("queuedNext", ["next(0n)", "next(x - 1n)", "next()"], [first, cleanup, ["D", "x - 1n"]]);
add("queuedArithmetic", ["next()", "next(x + 2n)", "next()"],
  [["Y", "x * (x + 1n)"], ["Y", "1n + x"], ["D", "x * 2n"]], `    try {
        yield await (x * x + x);
        if (x) { return x + x; }
        return 0n;
    } finally {
        yield x + 1n;
    }`);
add("queuedBroken", calls, [first, done, cleanup, error, end]);

// All triples include interruption before startup, interruption of a
// finally yield, and calls made after the generator is already closed.
const kinds = ["next", "return", "throw"];
for (const a of kinds) for (const b of kinds) for (const c of kinds) {
  add(undefined, [a, b, c].map((op, i) => op + "(x + " + (i + 1) + "n)"), [first, cleanup, done]);
}
// Also test abrupt finalizers and an explicit return of the sent value.
add(undefined, calls, [first, error, end, error, end], "    try { yield x; return x; } finally { throw x + 3n; }");
add(undefined, ["next(x)", "next(x + 2n)", "next()"], [first, done, end], "    return yield x;");
add(undefined, ["next()", "next()", "return(x + 2n)"], [error, end, done], "    throw x + 3n;");

function payload(v) {
  if (typeof v !== "bigint" && v !== undefined) throw Error("Unexpected generator payload");
  return String(v);
}

function describe(record) {
  if (record.status === "rejected") return "R(" + payload(record.reason) + ")";
  const { done, value } = record.value;
  if (typeof done !== "boolean" || !Object.hasOwn(record.value, "value")) throw Error("Malformed iterator result");
  return (done ? "D(" : "Y(") + payload(value) + ")";
}

// The exported wrapper returns an array of promises. _responses takes
// their observed settlements after draining, so no callback is passed
// into the generator. Each marker follows one actual generator job.
async function observe(use, check, x) {
  const events = [], counts = [];
  const stop = promiseHooks.createHook({ settled(p) { events.push(p); } });
  try {
    const refs = use(x);
    if (!Array.isArray(refs) || !refs.length || new Set(refs).size !== refs.length ||
        refs.some(p => !(p instanceof Promise))) throw Error("Expected distinct request promises");
    const set = new Set(refs);
    function mark() {
      const settled = events.filter(p => set.has(p));
      if (settled.some((p, i) => p !== refs[i])) throw Error("Request promises settled out of order");
      counts.push(settled.length);
      if (counts.length > 64) throw Error("Fixed fixture failed to drain");
      if (settled.length < refs.length) queueMicrotask(mark);
    }
    mark();
    const replies = await Promise.allSettled(refs);
    if (counts.at(-1) !== refs.length) throw Error("Missing final checkpoint");
    return [counts.join(","), replies.map(describe).join(","), check(x, replies)];
  } finally {
    stop();
  }
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-async-queue-"));
try {
  const paths = compile(dir, programs);
  const modeled = runLean("AsyncGeneratorQueueCases.lean", paths);
  const actual = [];
  for (const [i, stem] of paths.entries()) {
    const js = readFileSync(stem + ".js", "utf8");
    const name = programs[i][1] ?? "use";
    writeFileSync(stem + ".mjs", js + "\nexport { " + name + "_responses as check };\n");
    const api = await import(pathToFileURL(stem + ".mjs"));
    for (const x of inputs) actual.push([i, x, ...await observe(api[name], api.check, x)].join(" "));
  }
  compare(actual, modeled, "async generator queues, pending prefixes, ordered responses and assertions");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
