import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const base = String.raw`interface Cell {
    value?: bigint;
}

export class Marker {
    static accepts(item: Cell): boolean {
        return "value" in item && item instanceof Marker;
    }
}

export function adopt(item: Cell, parent: Cell | null): boolean {
    const accepted = Reflect.setPrototypeOf(item, parent);
    const repeated = Reflect.setPrototypeOf(item, parent);
    const matched = Marker.accepts(item);
    return accepted && repeated && matched;
}

function adopt_ensures(
    same: boolean,
    extensible: boolean,
    cycle: boolean,
    own: boolean,
    inherited: boolean,
    branded: boolean,
    accepted: boolean,
    repeated: boolean,
    matched: boolean,
    result: boolean
): boolean {
`;
const positive = base + String.raw`    return accepted === repeated &&
        accepted === (same || (extensible && !cycle)) &&
        matched === ((own || inherited) && branded) &&
        result === (accepted && matched);
}
`;
const negative = base + String.raw`    return accepted === (extensible && !cycle);
}
`;
for (const [name, source] of [["prototypeSpec", positive], ["prototypeSpecFault", negative]]) {
  if (readFileSync(new URL("../objects/" + name + ".ts", import.meta.url), "utf8") !== source) {
    throw Error("Unexpected prototype-spec fixture.");
  }
}

const sources = [[positive, true], [negative, false]];
const left = '"value" in item', right = "item instanceof Marker";
for (const [probe, formula] of [
  [left, "(own || inherited)"], [right, "branded"],
  [right + " && " + left, "(branded && (own || inherited))"],
  [left + " || " + right, "(own || inherited || branded)"],
  [right + " || " + left, "(branded || own || inherited)"],
]) {
  sources.push([positive.replace(left + " && " + right, probe)
    .replace("((own || inherited) && branded)", formula)
    .replace("accepted && repeated && matched", "accepted ? matched : !matched")
    .replace("(accepted && matched)", "(accepted ? matched : !matched)"), true]);
}
sources.push([positive.replace("(same || (extensible && !cycle))", "(same || extensible)"), false]);

function create(mod, n, kind) {
  function cell(proto, bit) {
    const obj = Object.create(proto);
    if (n & 1 << bit) {
      const field = n & 64
        ? { get() { throw Error("Membership test invoked an accessor."); } }
        : { value: 2n ** 130n, writable: false };
      Object.defineProperty(obj, "value", { ...field, enumerable: !!(n & 128), configurable: false });
    }
    return obj;
  }
  const marker = mod.Marker.prototype;
  const wrap = obj => n & 128 ? Object.create(obj) : obj;
  const old = kind === 5 ? null : wrap(cell(n & 16 ? marker : null, 2));
  const fresh = wrap(cell(n & 32 ? marker : null, 3));
  const item = cell(old, 1);
  if (!(n & 1)) Object.preventExtensions(item);
  const child = Object.create(Object.create(item));
  const parent = [old, fresh, item, child, null, null, marker, new mod.Marker()][kind];
  return { item, parent, old };
}

function call(mod, n, kind, trace) {
  const { item, parent, old } = create(mod, n, kind);
  const own = Object.hasOwn(item, "value");
  const extensible = Object.isExtensible(item);
  let cycle = false;
  for (let p = parent; p !== null; p = Reflect.getPrototypeOf(p)) cycle ||= p === item;
  const prior = mod.Marker.accepts(item);
  const result = mod.adopt(item, parent);
  const current = Reflect.getPrototypeOf(item);
  const status = [prior, current === old, current === parent];
  if (Object.hasOwn(item, "value") !== own || Object.isExtensible(item) !== extensible) {
    throw Error("Unexpected object mutation.");
  }
  if (!trace) return [...status, result, mod.Marker.accepts(item)];
  const [accepted, repeated, matched] = mod.locals;
  const inherited = current !== null && "value" in current;
  const branded = current === mod.Marker.prototype || current instanceof mod.Marker;
  const holds = mod.test(old === parent, extensible, cycle, own, inherited, branded,
    accepted, repeated, matched, result);
  return { projected: [...status, result, matched], holds,
    all: [...status, accepted, repeated, matched, result, holds] };
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-prototype-spec-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const stems = sources.map(([ts], i) => {
    const stem = join(dir, "prototype" + i);
    writeFileSync(stem + ".ts", ts);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...stems.map(stem => stem + ".ts")]);
  for (const stem of stems) renameSync(stem + ".js", stem + ".mjs");
  const modeled = runLean("PrototypeSpecCases.lean", stems);
  const actual = [];
  for (const [i, stem] of stems.entries()) {
    const [, valid] = sources[i];
    actual.push(stem + " verify " + valid);
    const mod = await import(pathToFileURL(stem + ".mjs"));
    const src = readFileSync(stem + ".mjs", "utf8").replace("const matched = Marker.accepts(item);",
      "const matched = Marker.accepts(item); locals = [accepted, repeated, matched];");
    writeFileSync(stem + "-observed.mjs", src +
      "\nexport let locals; export { adopt_ensures as test };\n");
    const probe = await import(pathToFileURL(stem + "-observed.mjs"));
    let every = true;
    for (let n = 0; n < 256; n++) {
      for (let kind = 0; kind < 8; kind++) {
        const expected = call(mod, n, kind, false);
        const { projected, holds, all } = call(probe, n, kind, true);
        if (projected.some((x, j) => x !== expected[j])) throw Error("Observation changed the result.");
        every &&= holds;
        actual.push([stem, n, kind, ...all].join(" "));
      }
    }
    if (every !== valid) throw Error("Unexpected contract verdict for " + stem);
  }
  compare(actual, modeled, "compiled prototype-spec observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
