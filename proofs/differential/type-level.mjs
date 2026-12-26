import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { run, runLean, typeCompilers } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

const compilers = typeCompilers();
const env = { ...process.env, GOMAXPROCS: "1", RAYON_NUM_THREADS: "1" };

function choices(domain) {
  // Masks include zero for never. Atom order and the Cartesian product
  // come from this manifest independently of Lean's row enumerator.
  const ts = [];
  for (let mask = 0; mask < 2 ** domain.length; mask++) {
    const subset = domain.filter((_, i) => mask & (1 << (domain.length - 1 - i)));
    ts.push(subset.join(" | ") || "never");
  }
  return ts;
}

function inputs(domains) {
  if (!domains.length) return [[]];
  const tail = inputs(domains.slice(1));
  return choices(domains[0]).flatMap(t => tail.map(other => [t, ...other]));
}

const sources = [];
function fixture(stem, names, failures = []) {
  const text = readFileSync(new URL("../types/" + stem + ".ts", import.meta.url), "utf8");
  sources.push({ stem, text, names, failures });
}

fixture("conditional", ["check_elements", "check_shadow", "check_empty", "check_no_candidate",
  "check_whole", "check_dist", "check_kept", ["Keep", ['"red"', "3", "false", "null", "undefined"]]]);
fixture("conditionalFault", ["check_elements", "check_fallback", ["Joined", ['"x"', '"y"']], "check_widening"],
  ["check_elements", "Joined", "check_widening"]);
fixture("template", ["check_product", "check_empty", "check_primitives", "check_pattern", "check_locked",
  "check_no_candidate", "check_match", ["Roundtrip", ['"id"', '"name"', '"\\uD83D\\uDCE6"', '""']]]);
fixture("templateFault", ["check_actual", "check_overlap", ["Tag", ['"id"', '"name"']]],
  ["check_actual", "Tag"]);

fixture("tupleInference", ["check_first", "check_tail", "check_last", "check_single", "check_middle",
  "check_edges", "check_readonly", "check_array", "check_swap", "check_fixed", "check_rest",
  "check_unknown", "check_uncertain", "check_reduced", "check_unreduced", ["Take", ['"red"', '"blue"', "0"]]]);
fixture("tupleInferenceFault", ["check_readonly", "check_empty", "check_mismatch", ["Take", ['"x"', '"y"']]],
  ["check_readonly", "check_mismatch", "Take"]);

// Broad primitive types, literal absorption, readonly variance, tuple
// positions and blocked versus distributive conditionals are all tested
// in the checker itself. Neither backend receives an emitted program.
const scalar = ["never", "unknown", "undefined", "null", "string", "number", "bigint", "boolean",
  "true", "false", "symbol", "0", "-1", "0n", "-13n", '"x"', '"\\uD800"', "0 | -1",
  "0 | number", "0n | bigint", '"x" | string', "true | false", "false | undefined", "null | undefined"];
const containers = ["never[]", "string[]", "readonly string[]", "unknown[]", "readonly unknown[]",
  '(0 | 1)[]', '0[] | 1[]', "[]", "readonly []", "readonly [never]", "[true]", "[boolean]",
  "readonly [false, 1]", "readonly [boolean, number]", 'readonly ["x"]', "string[] | number"];
const helpers = [
  "type ElementOf<T> = T extends readonly (infer U)[] ? U : 'fallback';",
  "type Writable<T> = T extends (infer U)[] ? U : 'fallback';",
  "type Whole<T> = [T] extends [ReadonlyArray<infer U>] ? U : 'fallback';",
  "type Each<T> = T extends number ? T[] : never;",
  "type Together<T> = [T] extends [number] ? T[] : never;",
  "type Keep<T> = T extends string | number | bigint ? T : never;",
  "type First<T> = T extends readonly [infer X, ...unknown[]] ? X : 'fallback';",
  "type FirstWritable<T> = T extends [infer X, ...unknown[]] ? X : 'fallback';",
  "type Last<T> = T extends readonly [...unknown[], infer X] ? X : 'fallback';",
  "type Tail<T> = T extends readonly [unknown, ...infer X] ? X : 'fallback';",
  "type LockedTail<T> = [T] extends [readonly [unknown, ...infer X]] ? X : 'fallback';",
  "type Rest<T> = [T] extends [readonly [...infer X]] ? X : 'fallback';",
  "type Edges<T> = T extends readonly [infer X, ...unknown[], infer X] ? X : 'fallback';",
  "type Middle<T> = T extends readonly [unknown, ...infer X, unknown] ? X : 'fallback';",
  "type IsOne<T> = T extends [1] ? true : false;",
  "type Drop<T> = T extends string | number | bigint ? never : T;",
];
const pairs = [];
for (const list of [scalar, containers]) {
  for (const a of list) for (const b of list) pairs.push([a, b]);
}
for (const t of scalar) {
  pairs.push(["Each<" + t + ">", "Together<" + t + ">"]);
  pairs.push(["Keep<" + t + "> | Drop<" + t + ">", t]);
}
for (const t of [...scalar, ...containers]) {
  pairs.push(["ElementOf<" + t + ">", "Writable<" + t + ">"]);
  pairs.push(["ElementOf<" + t + ">", "Whole<" + t + ">"]);
}

for (const t of [
  ...containers, "never", "unknown", "null", "[1, 2]", "[true, false]", "readonly [1, 2, 3]",
  "[1, 2, 3, 4]", "[1, 1] | [2, number]", "readonly [1] | [number]", "readonly [1] | number[]",
  "readonly [] | readonly string[]", "[1, 2] | 4", "readonly [1, 2] | [3, 4, 5]",
  "readonly [1, 2] | [3]", "[1, never]", "readonly [true, false] | [false, true]",
]) {
  pairs.push(["First<" + t + ">", "FirstWritable<" + t + ">"]);
  pairs.push(["Last<" + t + ">", "Edges<" + t + ">"]);
  pairs.push(["Tail<" + t + ">", "LockedTail<" + t + ">"]);
  pairs.push(["Middle<" + t + ">", "Rest<" + t + ">"]);
  pairs.push(["IsOne<Rest<" + t + ">>", "IsOne<LockedTail<" + t + ">>"]);
}

for (let i = 0; i < pairs.length; i += 64) {
  const page = pairs.slice(i, i + 64);
  const names = page.map((_, index) => "check_pair" + index);
  const body = page.map(([a, b], k) => "type " + names[k] + " = [" + a + ", " + b + "];");
  sources.push({ stem: "matrix" + i, names, text: [...helpers, ...body].join("\n") });
}
sources.push({
  stem: "product",
  text: "type check_pair<A extends 0 | 1, B extends boolean> = [[A, B], readonly [A, B]];\n" +
    "type check_dead<T extends never> = [T, never];",
  names: [["check_pair", ["0", "1"], ["false", "true"]], ["check_dead", []]],
});

// Each input below has a concrete assignment checked by both frontends.
// Lean must refuse the entire input until these cases are supported.
const excluded = [
  ["bound", "type Bound = 1; type check_dep<Bound extends 1|2, X extends Bound> = [X|1,1];",
    "No<check_dep<2,2>[0], check_dep<2,2>[1]>"],
  ["forward", "type Bound = 1; type check_dep<X extends Bound, Bound extends 1|2> = [X|1,1];",
    "No<check_dep<2,2>[0], check_dep<2,2>[1]>"],
  ["alias", "type Id<T> = T; type check_alias<T extends 0|1> = [Id<T> extends 0 ? 0 : 1,1];",
    "No<check_alias<0|1>[0], check_alias<0|1>[1]>"],
  ["tuple", "type check_split = [[boolean], [true] | [false]];",
    "Yes<check_split[0], check_split[1]>"],
];

const assertions = [
  "type Verify<T extends true> = T;",
  "type Yes<A, B> = [A] extends [B] ? true : false;",
  "type No<A, B> = [A] extends [B] ? false : true;",
];
let count = 0, rejected = 0, tests = 0;
function inspect(index, source, rows) {
  const lines = [source.text, ...assertions];
  const bad = [];
  function assert(a, b, holds) {
    const relation = holds ? "Yes" : "No";
    lines.push("type Probe" + tests++ + " = Verify<" + relation + "<" + a + ", " + b + ">>;");
  }
  for (const spec of source.names) {
    const [name, ...domains] = typeof spec === "string" ? [spec] : spec;
    let failed = false;
    for (const args of inputs(domains)) {
      const [file, task, fwd, rev, result, wanted, reverse, offending, ...params] = (rows[count] || "").split("\t");
      if (file !== String(index) || task !== name || JSON.stringify(args) !== JSON.stringify(params) ||
          !["true", "false"].includes(fwd) || !["true", "false"].includes(rev))
        throw Error("Unexpected assignment " + count + " in " + source.stem + " " + name + " " + rows[count]);
      const call = args.length ? "<" + args.join(", ") + ">" : "";
      const a = name + call + (name.startsWith("check_") ? "[0]" : "");
      const b = name.startsWith("check_") ? name + call + "[1]" : name + "_ensures" + call;
      lines.push("// " + count + " " + a + " / " + b);
      // Validate both computed types against their original source
      // aliases as well as each direction between the aliases.
      assert(a, result, true);
      assert(result, a, true);
      assert(b, wanted, true);
      assert(wanted, b, true);
      assert(a, b, fwd === "true");
      assert(b, a, rev === "true");
      if (fwd === "false" || rev === "false") {
        if (reverse !== String(fwd === "true") || offending === "-") throw Error("Wrong witness direction");
        assert(offending, reverse === "true" ? b : a, true);
        assert(offending, reverse === "true" ? a : b, false);
        failed = true;
        rejected++;
      } else if (reverse !== "-" || offending !== "-") throw Error("Spurious failing constituent");
      count++;
    }
    if (failed) bad.push(name);
  }
  if (source.failures && JSON.stringify(bad) !== JSON.stringify(source.failures))
    throw Error("Unexpected failing aliases in " + source.stem + " " + JSON.stringify(bad));
  return lines.join("\n") + "\n";
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-types-"));
try {
  const empty = join(dir, "empty");
  mkdirSync(empty);
  const paths = sources.map(({ stem, text }) => {
    const path = join(dir, stem + ".ts");
    writeFileSync(path, text);
    return path;
  });
  const unsupported = excluded.map(([stem, text]) => {
    const path = join(dir, stem + ".reject.ts");
    writeFileSync(path, text);
    return path;
  });
  const rows = runLean("TypeLevelCases.lean", [...paths, ...unsupported]);
  for (const [index, source] of sources.entries())
    writeFileSync(paths[index], inspect(index, source, rows));
  if (!count || count + excluded.length !== rows.length || !rejected) throw Error("Incomplete source coverage");
  for (const [index, [stem, text, check]] of excluded.entries()) {
    if (rows[count + index] !== "rejected " + (sources.length + index)) throw Error("Expected refusal of " + stem);
    const probe = "type Probe" + tests++ + " = Verify<" + check + ">;";
    writeFileSync(unsupported[index], [text, ...assertions, probe].join("\n") + "\n");
  }
  for (const [binary] of compilers) {
    run(binary, ["--ignoreConfig", "--strict", "--target", "esnext", "--module", "esnext",
      "--moduleResolution", "bundler", "--moduleDetection", "force", "--noEmit", "--pretty", "false",
      "--typeRoots", empty, ...paths, ...unsupported], env);
  }
  const names = compilers.map(([, name]) => name).join(" and ");
  console.log("Node " + process.version + " and Lean agreed on " + count + " type instantiations, including " +
    rejected + " counterexamples, " + excluded.length + " unsupported inputs and " + tests + " assertions checked by " + names + ".");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
