import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { promiseHooks } from "node:v8";
import { compare, runLean } from "./runner.mjs";
import { compile, inputs } from "./iteration-observer.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

const programs = [
  [`export function deferredRaceChain(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    const out = Promise.race([first.promise, second.promise]);
    if (x < 0n) {
        second.reject(x + 1n);
    } else {
        second.resolve(x);
    }
    first.resolve(x - 1n);
    return out.then(y => y + 1n).catch((e: bigint) => e).finally(() => {});
}

function deferredRaceChain_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}`, "deferredRaceChain"],
  [`export function deferredRaceFinally(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    second.reject(x + 1n);
    first.resolve(x - 1n);
    const out = Promise.race([first.promise, second.promise]);
    return out.then(y => y + 1n).finally(() => { throw x - 2n; });
}

function deferredRaceFinally_rejects(x: bigint, error: bigint): boolean {
    return error === x - 2n;
}`, "deferredRaceFinally"],
  [`export function deferredRaceChainBroken(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    second.reject(x + 1n);
    const out = Promise.race([first.promise, second.promise]);
    first.resolve(x - 1n);
    return out.then(y => y + 1n).finally(() => {});
}

function deferredRaceChainBroken_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}`, "deferredRaceChainBroken"],
  [`export function deferredRaceChainPending(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    const out = Promise.race([first.promise, second.promise]);
    return out.catch((e: bigint) => e).finally(() => { throw x; });
}

function deferredRaceChainPending_rejects(x: bigint, error: bigint): boolean {
    return error === x;
}`, "deferredRaceChainPending"],
];

function add(early, late, links, requirement, rejects = false) {
  const suffix = rejects ? "_rejects" : "_ensures";
  programs.push([`export function use(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    ${early}
    const out = Promise.race([first.promise, second.promise]);
    ${late}
    return out${links};
}
function use${suffix}(x: bigint, result: bigint): boolean {
    return result === ${requirement};
}`]);
}
const left = "first.resolve(x);";
const right = "second.reject(x + 1n);";
const pair = right + " " + left;
add("", left, ".then().then(y => y * x)", "x * x");
add(right, "", ".then(undefined, e => e - 1n)", "x");
add("", right, ".finally(() => x).finally(() => {})", "x + 1n", true);
add(pair, "", ".catch((e: bigint) => -e).then(y => y * 2n)", "x * 2n");
add(right, left, ".then(y => y * 2n).catch((e: bigint) => -e)", "-x - 1n");
add("", pair, ".then().catch((e: bigint) => e).finally(() => { throw x; })", "x", true);
add(left, right, ".then(y => { throw y + 1n; }).catch((e: bigint) => e).finally(() => {})", "x + 1n");
add("", left, ".finally(() => { if (x < 0n) { throw -x; } return x; }).catch((e: bigint) => -e)", "x");
add(left, "first.reject(0n); " + right, ".finally(() => {}).finally(() => x).then(y => y)", "x");
add("", "", ".then(() => 0n, () => 1n)", "0n");

// Track only the synchronous registration and jobs it spawns. The
// result observer, the caller's promises and marker jobs are excluded.
// A marker appended behind an existing group of jobs counts the group
// before any children of those jobs can execute.
async function observe(use, check, rejects, x) {
  const initial = [], known = new Set(), settled = new Set(), parentOf = new Map();
  const events = [], order = [], states = [], counts = [];
  let active = false, registering = true, jobs = 0, batch = 0;
  let result, completion;
  const stop = promiseHooks.createHook({
    init(p, parent) {
      if (!registering && !active) return;
      known.add(p);
      if (registering) initial.push(p);
      if (parent) parentOf.set(p, parent);
    },
    before(p) {
      if (!known.has(p)) return;
      active = true;
      ++jobs;
      ++batch;
    },
    settled(p) {
      if (!known.has(p)) return;
      settled.add(p);
      if (p === initial[0]) events.push("L");
      if (p === initial[1]) events.push("R");
    },
    after(p) {
      if (!known.has(p)) return;
      active = false;
      const parent = parentOf.get(p);
      if (parent !== initial[0] && parent !== initial[1]) return;
      order.push(parent === initial[0] ? "L" : "R");
      states.push(settled.has(result) ? "X" : settled.has(initial[2]) ? "S" : "P");
    }
  });
  try {
    result = use(x);
    registering = false;
    if (initial.length <= 5 || parentOf.get(initial[3]) !== initial[0]
      || parentOf.get(initial[4]) !== initial[1] || initial.at(-1) !== result) {
      throw Error("Unexpected race chain registration");
    }
    let previous = initial[2];
    for (const child of initial.slice(5)) {
      if (parentOf.get(child) !== previous) throw Error("Broken chain");
      previous = child;
    }
    states.push(settled.has(result) ? "X" : settled.has(initial[2]) ? "S" : "P");
    result.then(value => { completion = { failed: false, value }; },
      value => { completion = { failed: true, value }; });
    queueMicrotask(function marker() {
      if (!batch) return;
      counts.push(batch);
      batch = 0;
      if (!settled.has(result)) queueMicrotask(marker);
    });
    await new Promise(resolve => setImmediate(resolve));
    if (settled.has(result) !== Boolean(completion) || batch !== 0 || events.length !== order.length) {
      throw Error("Incomplete observation");
    }
  } finally {
    stop();
  }
  let output = "pending";
  if (completion) {
    if (typeof completion.value !== "bigint") throw Error("Expected a bigint result");
    output = (completion.failed ? "rejected" : "fulfilled") + "(" + completion.value + ")";
  }
  const ok = Boolean(completion && completion.failed === rejects && check(x, completion.value));
  return [events.join("") || "-", order.join("") || "-", states.join(""), jobs,
    counts.join(",") || "-", output, ok];
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-race-"));
try {
  const paths = compile(dir, programs);
  const modeled = runLean("PromiseRaceCases.lean", paths);
  const actual = [];
  for (const [i, stem] of paths.entries()) {
    const js = readFileSync(stem + ".js", "utf8");
    const name = programs[i][1] ?? "use";
    const rejects = js.includes("function " + name + "_rejects(");
    const post = name + (rejects ? "_rejects" : "_ensures");
    writeFileSync(stem + ".mjs", js + "\nexport { " + post + " as check };\n");
    const api = await import(pathToFileURL(stem + ".mjs"));
    for (const x of inputs) actual.push([i, x, ...await observe(api[name], api.check, rejects, x)].join(" "));
  }
  compare(actual, modeled, "deferred race chains, settlement, reaction order and FIFO job groups");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
