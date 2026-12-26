import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// The modules below come from one fixed source template. Arguments
// are enumerated locally and fixture texts are checked before use.
function source(configurable, parent, prevent, has, del, expected) {
  const methods = [];
  if (prevent) methods.push("preventExtensions(t) { " + prevent + " }");
  if (has) methods.push("has(t, key) { " + has + " }");
  if (del) methods.push("deleteProperty(t, key) { " + del + " }");
  const handler = methods.length ? "{\n        " + methods.join(",\n        ") + "\n    }" : "{}";
  const inherited = parent ? "    Object.setPrototypeOf(target, { value: " + parent + " });\n" : "";
  const [stopped, before, removed, after, own, extensible, value] = expected;
  return `interface Outcome {
    stopped: boolean | undefined;
    before: boolean | undefined;
    removed: boolean | undefined;
    after: boolean | undefined;
    own: boolean;
    extensible: boolean;
    value: bigint | undefined;
}

export function inspect(x: bigint, close: boolean, strict: boolean): Outcome {
    const target: { value?: bigint } = {};
${inherited}    Object.defineProperty(target, "value", { value: x + 1n, configurable: ${configurable} });
    const proxy = new Proxy(target, ${handler});
    let stopped: boolean | undefined;
    let before: boolean | undefined;
    let removed: boolean | undefined;
    let after: boolean | undefined;
    if (close) {
        try {
            if (strict) { Object.preventExtensions(proxy); stopped = true; }
            else { stopped = Reflect.preventExtensions(proxy); }
        } catch { stopped = undefined; }
    }
    try { before = "value" in proxy; } catch { before = undefined; }
    try {
        if (strict) { removed = delete proxy.value; }
        else { removed = Reflect.deleteProperty(proxy, "value"); }
    } catch { removed = undefined; }
    try { after = Reflect.has(proxy, "value"); } catch { after = undefined; }
    return {
        stopped, before, removed, after,
        own: Object.hasOwn(target, "value"),
        extensible: Object.isExtensible(target),
        value: target.value
    };
}

function inspect_ensures(x: bigint, close: boolean, strict: boolean, result: Outcome): boolean {
    return result.stopped === ${stopped} &&
        result.before === ${before} &&
        result.removed === ${removed} &&
        result.after === ${after} &&
        result.own === ${own} &&
        result.extensible === ${extensible} &&
        result.value === ${value};
}
`;
}

const stop = "(close ? true : undefined)";
const hide = "(close ? undefined : false)";
const fail = "(strict ? undefined : false)";
const deny = "return false;";
const agree = "return true;";
const change = "Reflect.deleteProperty(t, key); ";
const seal = "Object.preventExtensions(t); ";
const refused = "(close && !strict ? false : undefined)";
const missing = "undefined";
const examples = [
  ["visibilitySpec", source(true, null, null, deny, change + deny,
    [stop, hide, fail, false, false, "!close", missing]), true],
  ["visibilityFixed", source(false, null, seal + deny, deny, agree,
    [refused, missing, missing, missing, true, "!close", "x + 1n"]), true],
  ["visibilityInherited", source(true, "x - 1n", null, null, null,
    [stop, true, true, true, false, "!close", "x - 1n"]), true],
  ["visibilityFault", source(true, null, null, deny, change + deny,
    [stop, hide, fail, false, true, "!close", "x + 1n"]), false],
];
const modules = [];
for (const [name, ts, valid] of examples) {
  if (readFileSync(new URL("../objects/" + name + ".ts", import.meta.url), "utf8") !== ts) {
    throw Error("Unexpected visibility fixture.");
  }
  modules.push([ts, valid]);
}

// The operations can forward, tell the truth, report a failure after
// changing state, or report success while leaving the target untouched.
const effects = [null, [false, false], [false, true], [true, false], [true, true]];
function method(effect, statement) {
  return effect && ((effect[0] ? statement : "") + (effect[1] ? agree : deny));
}
for (const cfg of [false, true]) {
  for (const prevent of effects) {
    for (const has of [null, false, true]) {
      for (const del of effects) {
        const parent = modules.length % 2 ? "x - 1n" : null;
        const seals = !prevent || prevent[0];
        const stopped = !prevent || prevent[1] ? (seals ? stop : missing) : refused;
        const before = has !== false ? true : !cfg ? missing : seals ? hide : false;
        const erased = cfg && (!del || del[0]);
        const removed = !del ? (cfg ? true : fail) : !del[1] ? fail
          : !cfg ? missing : erased || !seals ? true : "(close ? undefined : true)";
        const after = erased ? (has ?? !!parent) : before;
        const value = erased ? (parent ?? missing) : "x + 1n";
        const spec = [stopped, before, removed, after, !erased, seals ? "!close" : true, value];
        const ts = source(cfg, parent, method(prevent, seal),
          has === null ? null : has ? agree : deny, method(del, change), spec);
        modules.push([ts, true]);
      }
    }
  }
}

function instrument(js) {
  return "export const log = [];\n" + js
    .replace(/Object\.setPrototypeOf\([^;]+;/, '$& log.push("parent");')
    .replace(/Object\.defineProperty\([^;]+;/, '$& log.push("define");')
    .replace("preventExtensions(t) {", '$& log.push("prevent");')
    .replace("has(t, key) {", '$& log.push("has");')
    .replace("deleteProperty(t, key) {", '$& log.push("delete");')
    .replace("after = Reflect.has", 'if (!Object.hasOwn(target, "value")) log.push("removed"); after = Reflect.has')
    .replaceAll("catch {", 'catch (error) { if (!(error instanceof TypeError)) throw error;')
    + "\nexport { inspect_ensures as test };\n";
}

function tryHas(cfg, inherited, mode, reply) {
  const target = inherited ? Object.create({ value: 2n }) : {};
  Object.defineProperty(target, "value", { value: 1n, configurable: cfg });
  if (mode === 1) Object.preventExtensions(target);
  let calls = 0;
  const { proxy, revoke } = Proxy.revocable(target, {
    has(t, key) {
      calls++;
      if (mode === 3 || mode === 4) Reflect.deleteProperty(t, key);
      if (mode === 2 || mode === 4) Object.preventExtensions(t);
      if (reply === 5) throw 7n;
      return [false, true, 0n, 1n, undefined][reply];
    }
  });
  if (mode === 5) revoke();
  let value;
  try {
    value = "value" in proxy;
  } catch (error) {
    if (error === 7n) value = "thrown";
    else if (error instanceof TypeError) value = "TypeError";
    else throw error;
  }
  return ["has", cfg, inherited, mode, reply, value, Object.hasOwn(target, "value"),
    Object.isExtensible(target), Reflect.has(target, "value"), calls].join(" ");
}

const inputs = [-(2n ** 160n), -1n, 0n, 1n, 2n ** 160n];
const dir = mkdtempSync(join(tmpdir(), "ts-verify-visibility-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = modules.map(([ts], i) => {
    const stem = join(dir, "visibility" + i);
    writeFileSync(stem + ".ts", ts);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("VisibilityCases.lean", stems);
  const actual = [];
  for (const [i, stem] of stems.entries()) {
    const [, valid] = modules[i];
    actual.push(stem + " verify " + valid);
    const { inspect } = await import(pathToFileURL(stem + ".mjs"));
    writeFileSync(stem + "-observed.mjs", instrument(readFileSync(stem + ".mjs", "utf8")));
    const probe = await import(pathToFileURL(stem + "-observed.mjs"));
    let every = true;
    for (const x of inputs) {
      for (const close of [false, true]) {
        for (const strict of [false, true]) {
          probe.log.length = 0;
          const o = inspect(x, close, strict);
          const observed = probe.inspect(x, close, strict);
          if (Object.keys(o).join(",") !== "stopped,before,removed,after,own,extensible,value" ||
              Object.keys(o).some(k => o[k] !== observed[k])) throw Error("Trace altered the result.");
          const holds = probe.test(x, close, strict, o);
          every &&= holds;
          actual.push([stem, x, close, strict, ...Object.values(o).map(String),
            holds, probe.log.join(",")].join(" "));
        }
      }
    }
    if (every !== valid) throw Error("Unexpected visibility verdict for " + stem);
  }
  for (const cfg of [false, true]) {
    for (const inherited of [false, true]) {
      for (let mode = 0; mode < 6; mode++) {
        for (let reply = 0; reply < 6; reply++) actual.push(tryHas(cfg, inherited, mode, reply));
      }
    }
  }
  compare(actual, modeled, "proxy visibility observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
