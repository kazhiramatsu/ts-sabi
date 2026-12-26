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

fixture("sequenceIndex", ["check_slot", "check_named", "check_all", "check_length",
  "check_empty", "check_implicit", "check_text", "check_size", "check_object", "check_bottom", "check_array", "check_arrayKey", "check_arity",
  "check_join", "check_lengths", "check_mixed", "check_keys", ["At", ["0", "1", "2"]]]);
fixture("sequenceIndexFault", ["check_slot", "check_bounds", "check_array", "check_never", "check_named",
  ["Column", ["0", "1"]]], ["check_slot", "check_bounds", "check_array", "check_never", "Column"]);

fixture("optionalAssignment", ["check_omitted", "check_weak_left", "check_weak_right",
  "check_overlap", "check_undefined", "check_utility", ["View", ["1", "2", "undefined"]]]);
fixture("optionalAssignmentFault", ["check_disjoint", "check_overlap", "check_required",
  "check_undefined", "check_empty", ["View", ['"x"', '"y"']]],
  ["check_disjoint", "check_overlap", "check_required", "check_undefined", "View"]);

fixture("optionalConditions", ["check_closed", "check_each", "check_whole", "check_never",
  "check_empty", "check_extract", "check_exclude", "check_saved", "check_keys", "check_bridge",
  "check_disjoint", "check_overlap", "check_partition", ["Selected", ["1", "2", "undefined"]],
  ["Shares", ['"x"', '"y"']]]);
fixture("optionalConditionsFault", ["check_disjoint", "check_bridge", "check_extract",
  "check_exclude", "check_keys", ["Single", ["1", "2"]]],
  ["check_disjoint", "check_bridge", "check_extract", "check_keys", "Single"]);

fixture("conditional", ["check_elements", "check_shadow", "check_empty", "check_no_candidate",
  "check_whole", "check_dist", "check_kept", ["Keep", ['"red"', "3", "false", "null", "undefined"]]]);
fixture("conditionalFault", ["check_elements", "check_fallback", ["Joined", ['"x"', '"y"']], "check_widening"],
  ["check_elements", "Joined", "check_widening"]);
fixture("templateSplit", ["check_path", "check_empty", "check_overlap", "check_affix", "check_last",
  "check_merge", "check_join", "check_whole", "check_none", "check_no_letters", "check_missing",
  "check_unit", "check_pair", "check_isolated", "check_shadow",
  ["Directory", ['"a/b"', '"c/d"', '"a/b/c"', '"other"']]]);
fixture("templateSplitFault", ["check_late", "check_first", "check_merge", "check_empty",
  "check_separator", ["Last", ['"x/y"', '"x/y/z"']]],
  ["check_late", "check_first", "check_merge", "check_empty", "Last"]);
fixture("template", ["check_product", "check_empty", "check_primitives", "check_pattern", "check_locked",
  "check_no_candidate", "check_match", ["Roundtrip", ['"id"', '"name"', '"\\uD83D\\uDCE6"', '""']]]);
fixture("templateFault", ["check_actual", "check_overlap", ["Tag", ['"id"', '"name"']]],
  ["check_actual", "Tag"]);

fixture("tupleInference", ["check_first", "check_tail", "check_last", "check_single", "check_middle",
  "check_edges", "check_readonly", "check_array", "check_swap", "check_fixed", "check_rest",
  "check_unknown", "check_uncertain", "check_reduced", "check_unreduced", ["Take", ['"red"', '"blue"', "0"]]]);
fixture("tupleInferenceFault", ["check_readonly", "check_empty", "check_mismatch", ["Take", ['"x"', '"y"']]],
  ["check_readonly", "check_mismatch", "Take"]);

fixture("records", ["check_keys", "check_known", "check_common", "check_values", "check_readonly",
  "check_narrow", "check_shadow", "check_empty", "check_never", "check_unknown", "check_template",
  ["Lookup", ['"id"', '"name"', '"active"', '"data-key"']]]);
fixture("recordsFault", ["check_common", "check_index", "check_extra", ["Field", ['"ok"', '"retries"']]],
  ["check_common", "check_extra", "Field"]);

fixture("mapped", ["check_preserve", "check_readonly", "check_optional", "check_required",
  "check_explicit", "check_roundtrip", "check_distribute", "check_concrete", "check_empty",
  "check_literals", ["Flags", ['"a"', '"b"']]]);
fixture("mappedFault", ["check_optional", "check_required", "check_union", ["Flag", ['"a"', '"b"']]],
  ["check_optional", "check_union", "Flag"]);

fixture("objectInference", ["check_each", "check_entire", "check_optional", "check_undefined",
  "check_collect", "check_pair", "check_locked", "check_never", "check_unknown", "check_empty",
  "check_nullish", "check_tagged", "check_scope", ["Unbox", ['"a"', "2", "false", "undefined"]]]);
fixture("objectInferenceFault", ["check_locked", "check_optional", "check_repeat", ["Unbox", ['"x"', '"y"']]],
  ["check_locked", "check_repeat", "Unbox"]);

fixture("remap", ["check_public", "check_prefix", "check_keys", "check_empty", "check_never",
  "check_zero", "check_union", "check_reused", "check_together", "check_separate",
  ["Mask", ['"a"', '"b"']]]);
fixture("remapFault", ["check_collision", "check_zero", "check_filtered", ["Show", ['"a"', '"b"']]],
  ["check_collision", "check_filtered", "Show"]);

fixture("utilities", ["check_optional", "check_restore", "check_explicit", "check_single",
  "check_common", "check_distribute", "check_extract", "check_record", "check_empty", "check_unknown",
  "check_nullish", ["Select", ['"id"', '"tag"', '"active"']],
  ["Present", ['"a"', "2", "false", "null", "undefined"]]]);
fixture("utilitiesFault", ["check_union", "check_restored", "check_absent", "check_broad",
  ["Present", ['"a"', "null", "undefined"]]], ["check_union", "check_restored", "check_broad", "Present"]);
fixture("utilitiesShadow", ["check_pick", "check_exclude", "check_bound", "check_library"]);

fixture("stringMapping", ["check_name", "check_optional", "check_keys", "check_collision",
  "check_upper", "check_lower", "check_suffix", "check_head", "check_pair", "check_japanese",
  "check_surrogate", "check_empty", "check_bottom", ["EventName", ['"id"', '"name"', '"URL"', '""']]]);
fixture("stringMappingFault", ["check_first", "check_merge", "check_expand", "check_dot", "check_tail",
  ["Title", ['"a"', '"b"']]], ["check_first", "check_expand", "check_dot", "check_tail", "Title"]);
fixture("stringMappingShadow", ["check_upper", "check_lower", "check_duo",
  ["check_param", ['"z"']], "check_skip"]);

fixture("sequenceUtilities", ["check_frozen", "check_array", "check_tuple", "check_partial",
  "check_never", "check_empty", "check_scalar", "check_top", "check_unknown", "check_union", "check_flip", "check_strip",
  ["Values", ["1", '"a"', "null", "undefined"]]]);
fixture("sequenceUtilitiesFault", ["check_frozen", "check_required", "check_tuple", "check_never",
  ["Values", ['"a"', "undefined"]]], ["check_frozen", "check_required", "check_tuple", "Values"]);

fixture("sequenceUtilitiesShadow", ["check_array", "check_tuple", "check_required", "check_param"]);

fixture("functionUtilities", ["check_p", "check_r", "check_arity", "check_second",
  "check_empty", "check_bottom", "Args", "check_tag", "check_key", "check_response",
  ["PickArg", ["0", "1", "2"]]]);
fixture("functionUtilitiesFault", ["check_order", "check_readonly", "check_r",
  "check_count", "check_second", "Result"],
  ["check_order", "check_readonly", "check_r", "check_count", "Result"]);

fixture("typeQuery", ["check_value", "check_alias", "check_readonly", "check_length",
  "check_element", "check_slot", "check_empty", "check_local", "check_utility",
  "check_parameter", "check_result", ["Tag", ['"red"', '"blue"']]]);
fixture("typeQueryFault", ["check_widening", "check_mutable", "check_slot",
  "check_length", "check_last", "check_element"],
  ["check_widening", "check_mutable", "check_slot", "check_length", "check_element"]);

// Broad primitive types, literal absorption, readonly variance, tuple
// positions and blocked versus distributive conditionals are all tested
// in the checker itself. Neither backend receives an emitted program.
sources.push({
  stem: "closedProjection",
  text: "type R<T> = { [P in keyof T]-?: T[P] };\n" +
    "type A<T> = { x?: T };\n" +
    "type B = { x?: 1 | undefined; y: 2 | undefined };\n" +
    "type check_direct = [Required<A<undefined>>['x'], never];\n" +
    "type check_alias = [R<A<1 | undefined>>['x'], 1];\n" +
    "type check_read<K extends 'x' | 'y'> = [Required<B>[K], R<B>[K]];\n" +
    "type check_literal = [R<{x?: undefined}>['x'], undefined];",
  names: ["check_direct", "check_alias", ["check_read", ['\"x\"', '\"y\"']], "check_literal"],
  failures: ["check_literal"],
});
sources.push({
  stem: "shadowRequired",
  text: "type Required<T> = T; type A<T> = Required<{ x?: T }>['x'];\n" +
    "type check_shadow = [A<undefined>, undefined];",
  names: ["check_shadow"], failures: [],
});

const scalar = ["never", "unknown", "undefined", "null", "string", "number", "bigint", "boolean",
  "true", "false", "symbol", "0", "-1", "0n", "-13n", '"x"', '"\\uD800"', "0 | -1",
  "0 | number", "0n | bigint", '"x" | string', "true | false", "false | undefined", "null | undefined"];
const containers = ["never[]", "string[]", "readonly string[]", "unknown[]", "readonly unknown[]",
  '(0 | 1)[]', '0[] | 1[]', "[]", "readonly []", "readonly [never]", "[true]", "[boolean]",
  "readonly [false, 1]", "readonly [boolean, number]", 'readonly ["x"]', "string[] | number"];
const records = [
  "{ id: 1 }", "{ readonly id: number }", "{ id: 1; name: string }", "{ id: true }",
  "{ id: false }", "{ id: never }", "{ name: string }", "{ name: 'ok'; status: 0 }",
  "{ id: boolean; status: 1 }", "{ id: unknown }", "{ '😀': string }", "{ '1': 'tag' }",
];
const optional = [
  "{ id: 1 }", "{ readonly id: 1 }", "{ id?: 1 }", "{ readonly id?: 1 }",
  "{ id: 1 | undefined }", "{ id?: 1 | undefined }", "{ id?: never }", "{ id?: undefined }",
  "{ id: unknown }", "{ id?: unknown }", "{ id?: boolean }", "{ id: boolean | undefined }",
];
// Test each direction even where one source has no explicit member in
// common with an all-optional target. Include {} and mapped types
// without declared keys separately, along with matching and mismatching keys.
const omitted = [
  "{}", "{ id: 1 }", "{ id?: 1 }", "{ name?: 1 }", "{ id: 1; name?: 1 }",
  "{ id?: never }", "{ id?: undefined }", "{ id?: unknown }", "{ id?: 1; name?: 2 }",
  "{ id?: 2; name?: 2 }", "{ name: 1; active?: boolean }", "{ readonly id: 1; status?: 0 }",
  "Partial<{ id: 1; name: 1 }>", "Record<never, unknown>", "Pick<{ id?: 1; name: 1 }, 'id'>",
  "NonNullable<unknown>", "{ id: never; name?: 2 }", "{ '1'?: 1 }",
  "{ '😀'?: 2 }", "{ '😀'?: 2; '1'?: 1 }",
];
const helpers = [
  "type PathParts<T> = T extends `${infer L}/${infer R}` ? [L,R] : never;",
  "type BothParts<T> = T extends `${infer K}/${infer K}` ? K : never;",
  "type SplitHead<T> = T extends `${infer H}${infer R}` ? [H,R] : never;",
  "type Inside<T> = T extends `<${infer L}aa${infer R}>` ? [L,R] : false;",
  "type MatchObject<T,U> = T extends U ? 1 : 0;",
  "type TakeObject<T,U> = T extends U ? T : never;",
  "type DropObject<T,U> = T extends U ? never : T;",
  "type Mutable<T> = { -readonly [P in keyof T]: T[P] };",
  "type Optional<T> = { [P in keyof T]+?: T[P] };",
  "type RequiredOnly<T> = { [P in keyof T]-?: T[P] };",
  "type Prefix<T> = { [K in keyof T as `key_${K & string}`]: T[K] };",
  "type ToName<T extends string> = `key_${T}`;",
  "type DropId<T> = T extends 'id' ? never : T;",
  "type WithoutId<T> = { [K in keyof T as K extends 'id' ? never : K]: T[K] };",
  "type Clear<T> = { [K in keyof T as never]: T[K] };",
  "type AllValues<T> = { [K in keyof T as 'all']: T[K] };",
  "type AllKeys<T> = { [K in keyof T as 'all']: K };",
  "type Grouped<T> = { [K in keyof T as 'all']: [K] extends ['id'] ? 1 : 2 };",
  "type Separated<T> = { [K in keyof T as 'all']: K extends 'id' ? 1 : 2 };",
  "type V = 'outer';",
  "type ReadId<T> = T extends { readonly id: infer V } ? V : 'absent';",
  "type WholeId<T> = [T] extends [{ id: infer V }] ? V : 'absent';",
  "type PairId<T> = T extends { id: infer V; extra: infer W } ? [V, W] : never;",
  "type CollectId<T> = [T] extends [{ id: infer X; extra: infer X }] ? X : never;",
  "type TaggedId<T> = T extends { id: infer X; tag: 'on' | 'ok' } ? X : never;",
  "type TaggedAll<T> = [T] extends [{ id: infer X; tag: 'on' | 'ok' }] ? X : never;",
  "type P = 'shadowed';",
  "type Labels<T> = { [P in keyof T]: P };",
  "type Copy<T> = { [P in keyof T]: T[P] };",
  "type Freeze<T> = { readonly [P in keyof T]: T[P] };",
  "type Loose<T> = { -readonly [P in keyof T]?: T[P] };",
  "type Strip<T> = { -readonly [P in keyof T]-?: T[P] };",
  "type Old = { hidden: 0 };",
  "type Keys<Old> = keyof Old;",
  "type Values<Old> = Old[keyof Old];",
  "type EachValue<T> = T extends unknown ? T[keyof T] : never;",
  "type EachKey<T> = T extends unknown ? keyof T : never;",
  "type IdOf<T> = T extends { id: unknown } ? T['id'] : never;",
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
for (const list of [scalar, containers, records, optional, omitted]) {
  for (const a of list) for (const b of list) pairs.push([a, b]);
}
// Compare branch selection explicitly before examining the selected object.
// In particular {} and a nonempty weak type can assign both ways.
for (const [i, a] of omitted.entries()) {
  for (const b of omitted) {
    const args = a + ", " + b;
    pairs.push(["MatchObject<" + args + ">", "[Extract<" + args + ">] extends [never] ? 0 : 1"]);
    pairs.push(["[" + a + "] extends [" + b + "] ? 1 : 0",
      "[Exclude<" + args + ">] extends [never] ? 1 : 0"]);
  }
  const other = omitted[(i + 1) % omitted.length];
  const args = a + " | " + other + ", { id?: 1; tag?: 2 }";
  pairs.push(["TakeObject<" + args + ">", "Extract<" + args + ">"]);
  pairs.push(["DropObject<" + args + ">", "Exclude<" + args + ">"]);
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

for (const a of records) for (const b of [records[0], records[2], records[7]]) {
  const obj = a + " | " + b;
  pairs.push(["Keys<" + obj + ">", "EachKey<" + obj + ">"]);
  pairs.push(["Values<" + obj + ">", "EachValue<" + obj + ">"]);
  pairs.push(["IdOf<" + obj + ">", "IdOf<" + a + "> | IdOf<" + b + ">"]);
}

for (const row of optional) {
  pairs.push(["Copy<" + row + ">", row]);
  pairs.push(["Freeze<" + row + ">", row]);
  pairs.push(["Loose<" + row + ">", row]);
  pairs.push(["Strip<" + row + ">", row]);
  pairs.push(["Strip<Loose<" + row + ">>", row]);
  pairs.push(["Labels<" + row + ">['id']", "'id'"]);
  pairs.push(["{ [K in keyof " + row + "]-?: (" + row + ")[K] }", "Strip<" + row + ">"]);
}
for (const row of records) {
  const obj = row + " | { id: 4; extra: 2 }";
  pairs.push(["EachKey<Copy<" + obj + ">>", "EachKey<" + obj + ">"]);
  pairs.push(["EachValue<Loose<" + obj + ">>", "EachValue<" + obj + "> | undefined"]);
}

for (const row of [...records, ...optional, "never", "unknown", "null", "undefined",
  "{ id: 1; extra: 2 } | { id: 3; extra: 4 }", "{ id: 1 } | { other: 2 }",
  "{ id: 1 } | { id?: 2 }", "{ id: 1 } | { id: number }", "{ id: true } | null",
  "{ id: 1; tag: 'on' } | { id: 2; tag: 'off' }", "{ id: 1; tag: 'ok' | 'on' }",
]) {
  const mixed = row + " | { id: 'x'; extra: 'y'; tag: 'on' }";
  pairs.push(["ReadId<" + row + ">", "WholeId<" + row + ">"]);
  pairs.push(["ReadId<" + mixed + ">", "WholeId<" + mixed + ">"]);
  pairs.push(["CollectId<" + mixed + ">", "ReadId<" + mixed + ">"]);
  pairs.push(["PairId<" + mixed + ">", "readonly [unknown, unknown]"]);
  pairs.push(["TaggedId<" + mixed + ">", "TaggedAll<" + mixed + ">"]);
}

for (const row of [...records, ...optional, "{}", "never",
  "{ id: 1; alt: 2 } | { id: 3; other: 4 }", "{ readonly id?: 1; readonly age?: 2 }",
  "{ marker: never; age: false }", "{ id: 1 } | { alternate: 2 }"]) {
  pairs.push(["keyof Prefix<" + row + ">", row === "never" ? "keyof never" : "ToName<keyof (" + row + ")>"]);
  pairs.push(["EachValue<Prefix<" + row + ">>", "EachValue<" + row + ">"]);
  pairs.push(["EachKey<WithoutId<" + row + ">>", "DropId<EachKey<" + row + ">>"]);
  pairs.push(["Clear<" + row + ">", row === "never" ? "never" : "{}"]);
  if (row === "{}" || row === "never") continue;
  pairs.push(["AllValues<" + row + ">['all']", "EachValue<" + row + ">"]);
  pairs.push(["AllKeys<" + row + ">['all']", "EachKey<" + row + ">"]);
  pairs.push(["Grouped<" + row + ">['all']", "Separated<" + row + ">['all']"]);
}

// Compare the selected library aliases to the actual type declarations
// supplied by each compiler, including branch-preserving transformations
// and single projections over a union of object types.
for (const row of [...records, ...optional, "{}", "never",
  "{ id: 1; alt: 2 } | { id: 3; other: 4 }", "{ id?: true } | { id?: false }",
  "{ id: 1 } | { id?: 2 }", "{ id: 1 } | { alternate: 2 }"]) {
  pairs.push(["Partial<" + row + ">", "Loose<" + row + ">"]);
  pairs.push(["Required<" + row + ">", "Strip<" + row + ">"]);
  pairs.push(["Readonly<" + row + ">", "Freeze<" + row + ">"]);
  if (row.includes("} | {") && row.includes("?")) {
    // Whole negative comparisons can split a union-valued discriminant.
    // The refusal cases below check that guard. Here compare the reads.
    pairs.push(["EachValue<Required<Partial<" + row + ">>>", "EachValue<" + row + ">"]);
  } else pairs.push(["Required<Partial<" + row + ">>", row]);
  pairs.push(["EachKey<Readonly<" + row + ">>", "EachKey<" + row + ">"]);
}
for (const row of [...optional, "{ id: 1; alt: 2 } | { id: 3; other: 4 }",
  "{ id?: true } | { id?: false }", "{ readonly id: 1 } | { readonly id: 2 }"]) {
  pairs.push(["Pick<" + row + ", 'id'>", "Omit<" + row + ", 'absent'>"]);
  pairs.push(["Pick<" + row + ", 'id'>['id']", "Required<" + row + ">['id']"]);
  pairs.push(["keyof Omit<" + row + ", 'id'>", "never"]);
}
for (const t of scalar) {
  pairs.push(["Record<'a' | 'b', " + t + ">", "{ a: " + t + "; b: " + t + " }"]);
  pairs.push(["NonNullable<" + t + ">", t === "unknown" ? "{}" : "Exclude<" + t + ", null | undefined>"]);
  for (const mask of ["string | number | bigint", "false | 0", "null | undefined", "unknown", "never"]) {
    const includes = "Extract<" + t + ", " + mask + ">";
    const excludes = "Exclude<" + t + ", " + mask + ">";
    pairs.push([includes, excludes]);
    pairs.push([includes + " | " + excludes, t]);
  }
}
// Copies across scalar, array and tuple alternatives preserve the shape
// of each branch. Required removes undefined from array indices, while
// explicitly required tuple slots retain it.
for (const t of scalar) {
  for (const helper of ["Copy", "Partial", "Required", "Readonly"]) {
    pairs.push([helper + "<" + t + ">", t === "unknown" ? "{}" : t]);
  }
  const array = "readonly (" + t + ")[]";
  const tuple = "readonly [" + t + "]";
  pairs.push(["Readonly<(" + t + ")[]>", array]);
  pairs.push(["ReadonlyArray<" + t + ">", array]);
  pairs.push(["Optional<ReadonlyArray<" + t + ">>", "Partial<" + array + ">"]);
  pairs.push(["RequiredOnly<ReadonlyArray<" + t + ">>", "Required<" + array + ">"]);
  pairs.push(["Mutable<" + array + ">", "(" + t + ")[]"]);
  pairs.push(["Required<" + tuple + ">", tuple]);
  pairs.push(["Readonly<[" + t + "]>", tuple]);
  pairs.push(["ElementOf<Partial<" + array + ">>", t + " | undefined"]);
  pairs.push(["ElementOf<Required<" + array + ">>", "Exclude<" + t + ", undefined>"]);
  pairs.push(["ElementOf<Required<Partial<" + array + ">>>", "ElementOf<" + tuple + ">"]);
}
for (const row of [...containers, "readonly (1 | undefined)[]", "undefined[]", "[undefined]",
  "readonly [unknown, 1 | undefined]", "readonly [1, true] | boolean[] | null",
  "readonly [2] | 3[] | { id: 1 } | undefined"]) {
  pairs.push(["Copy<" + row + ">", row]);
  pairs.push(["Freeze<" + row + ">", "Readonly<" + row + ">"]);
  pairs.push(["RequiredOnly<" + row + ">", "Required<" + row + ">"]);
  pairs.push(["Mutable<Readonly<" + row + ">>", "Mutable<" + row + ">"]);
}
for (const row of ["1[]", "readonly []", "readonly never[]", "string[] | number", "readonly unknown[]"]) {
  pairs.push(["Optional<" + row + ">", "Partial<" + row + ">"]);
  pairs.push(["Loose<" + row + ">", "Mutable<Partial<" + row + ">>"]);
}
// Type-level indexing projects a declared element type even if a
// runtime array might be shorter. Array and tuple lengths differ.
for (const t of scalar) {
  const array = "ReadonlyArray<" + t + ">";
  const tuple = "(readonly [" + t + ", 7])";
  for (const key of ["0", "52", "number", "'0'", "'9007199254740991'"]) {
    pairs.push([array + "[" + key + "]", t]);
  }
  pairs.push([array + "['length']", "number"]);
  pairs.push([array + "[0 | 'length']", t + " | number"]);
  pairs.push([tuple + "['length']", "2"]);
  for (const key of ["0", "'0'", "-0"]) pairs.push([tuple + "[" + key + "]", t]);
  for (const key of ["number", "0 | 1", "'0' | 1"]) {
    pairs.push([tuple + "[" + key + "]", t + " | 7"]);
  }
  pairs.push(["(" + array + " | " + tuple + ")[1]", t + " | 7"]);
  pairs.push(["(" + array + " | " + tuple + ")['length']", "number"]);
  pairs.push([array + "[never]", t], [tuple + "[never]", t + " | 7"]);
}
for (const key of ["0", "'1'", "number", "never", "'length'"]) {
  const want = key === "'length'" ? "number" : "string";
  pairs.push(["string[" + key + "]", want], ["'abc'[" + key + "]", want]);
}
pairs.push(["(1[] | 'x')[never]", "1 | string"], ["(1[] | [2])[never]", "1 | 2"]);
pairs.push(["-0", "0"], ["never[number]", "never"], ["(readonly [])[number]", "never"]);
// Exercise every Latin-1 code unit and the non-ASCII cases in the
// accepted table. Both type checkers independently evaluate the mapping.
// Capitalization only changes the first unit, even if it expands.
const units = [...Array.from({ length: 256 }, (_, n) => String.fromCharCode(n)),
  "İ", "ı", "Ÿ", "\u0307", "μ", "Μ", "あ", "カ", "名", "😀", "🙏", "\ud800", "\udfff", ""];
for (const u of units) {
  const x = u + "zB";
  for (const [op, value] of [
    ["Uppercase", x.toUpperCase()],
    ["Lowercase", x.toLowerCase()],
    ["Capitalize", x.charAt(0).toUpperCase() + x.slice(1)],
    ["Uncapitalize", x.charAt(0).toLowerCase() + x.slice(1)],
  ]) {
    pairs.push([op + "<" + JSON.stringify(x) + ">", JSON.stringify(value)]);
  }
}
// The adjacent case consumes one character. String iteration keeps a
// surrogate pair together and emits an isolated surrogate on its own.
const edges = ["", "a", "b", "/", "ab", "b/c", "aa", "あ", "📦", "\uD83D", "\uDCE6"];
for (const left of edges) {
  for (const right of edges) {
    const name = left + "/" + right;
    const i = name.indexOf("/");
    const head = JSON.stringify(name.slice(0, i));
    const tail = JSON.stringify(name.slice(i + 1));
    pairs.push(["PathParts<" + JSON.stringify(name) + ">", "[" + head + ", " + tail + "]"]);
    pairs.push(["BothParts<" + JSON.stringify(name) + ">", head + " | " + tail]);
    const full = left + right;
    const [first, ...rest] = Array.from(full);
    const want = first === undefined ? "never" :
      "[" + JSON.stringify(first) + ", " + JSON.stringify(rest.join("")) + "]";
    pairs.push(["SplitHead<" + JSON.stringify(full) + ">", want]);
  }
}
for (const letter of ["", "a", "aa", "aaa", "aaaa", "abaaa", "abaaab", "aaba", "あaab", "aaaaa"]) {
  const i = letter.indexOf("aa");
  const want = i < 0 ? "false" :
    "[" + JSON.stringify(letter.slice(0, i)) + ", " + JSON.stringify(letter.slice(i + 2)) + "]";
  pairs.push(["Inside<" + JSON.stringify("<" + letter + ">") + ">", want]);
}
for (const base of ["false", "number", "string", "unknown", "bigint[]", "{ x: 1 }", "never"]) {
  pairs.push(["PathParts<" + base + ">", "never"], ["SplitHead<" + base + ">", "never"]);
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
const objectMembers = ["constructor", "toString", "toLocaleString", "valueOf", "hasOwnProperty",
  "isPrototypeOf", "propertyIsEnumerable"];
const excluded = [
  ["queryShadow", "const x = 1 as const; type F = (x: 2) => typeof x; type check_x = [ReturnType<F>, 2];",
    "Both<check_x[0], check_x[1]>"],
  ["queryForward", "type check_x = [typeof x, 1]; const x = 1 as const;",
    "Both<check_x[0], check_x[1]>"],
  ["queryMutable", "let x = 1; type check_x = [typeof x, number];",
    "Both<check_x[0], check_x[1]>"],
  ["queryWide", "const x = [1, 2]; type check_x = [typeof x, number[]];",
    "Both<check_x[0], check_x[1]>"],
  ["queryReference", "const a = 1 as const; const x = [a] as const; type check_x = [typeof x, readonly [1]];",
    "Both<check_x[0], check_x[1]>"],
  ["queryQualified", "const x = [1] as const; type check_x = [typeof x.length, 1];",
    "Both<check_x[0], check_x[1]>"],
  ["fnThis", "type F = (this: 1, x: 2) => 3; type check_signature = [Parameters<F>, [2]];",
    "Both<check_signature[0], check_signature[1]>"],
  ["fnOptional", "type F = (x?: 1) => 2; type check_signature = [Parameters<F>, [x?: 1]];",
    "Both<check_signature[0], check_signature[1]>"],
  ["fnRest", "type F = (...args: [1, boolean]) => 2; type check_signature = [Parameters<F>, [1, boolean]];",
    "Both<check_signature[0], check_signature[1]>"],
  ["fnOverload", "type F = { (x: 1): 2; (x: 2): 3 }; type check_signature = [ReturnType<F>, 3];",
    "Both<check_signature[0], check_signature[1]>"],
  ["fnPolymorphic", "type F = <T>(x: T) => T; type check_signature = [ReturnType<F>, unknown];",
    "Both<check_signature[0], check_signature[1]>"],
  ["fnTypeArgument", "type F<T> = (x: T) => T; type check_signature = [Parameters<F<1>>, [1]];",
    "Both<check_signature[0], check_signature[1]>"],
  ["fnIndirect", "type F = (x: 1) => 2; type G = F; type check_signature = [Parameters<G>, [1]];",
    "Both<check_signature[0], check_signature[1]>"],
  ["fnForward", "type check_signature = [Parameters<F>, [1]]; type F = (x: 1) => 2;",
    "Both<check_signature[0], check_signature[1]>"],
  ["fnShadowP", "type Parameters<T> = [2]; type F = (x: 1) => 2; type check_signature = [Parameters<F>, [2]];",
    "Both<check_signature[0], check_signature[1]>"],
  ["fnShadowR", "type F = (x: 1) => 2; type check_signature = [ReturnType<F>, 3]; type ReturnType<T> = 3;",
    "Both<check_signature[0], check_signature[1]>"],
  ["fnBound", "type F = (x: 1) => 2; type check_signature<F extends () => 3> = [ReturnType<F>, 3];",
    "Both<check_signature<() => 3>[0], 3>"],
  ["fnNever", "type F = (x: never) => 1; type check_signature = [ReturnType<F>, 1];",
    "0 extends (1 & check_signature[0]) ? true : false"],
  ["fnAliasNever", "type Bottom = Exclude<1, 1>; type F = (x: 1, y: Bottom) => 2; type check_signature = [ReturnType<F>, 2];",
    "0 extends (1 & check_signature[0]) ? true : false"],
  ["fnAny", "type F = (x: 1) => any; type check_signature = [ReturnType<F>, 1];",
    "0 extends (1 & check_signature[0]) ? true : false"],
  ["fnNested", "type F = (x: [1]) => 2; type check_signature = [Parameters<F>, [[1]]];",
    "Both<check_signature[0], check_signature[1]>"],
  ["fnUnion", "type A = (x: 1) => 2; type B = (x: 2) => 3; type F = A | B; type check_signature = [ReturnType<F>, 2 | 3];",
    "Both<check_signature[0], check_signature[1]>"],
  ["splitThree", "type check_split = ['a/b/c' extends `${infer A}/${infer B}/${infer C}` ? B : never, 'b'];",
    "Both<check_split[0], 'b'>"],
  ["splitConstrained", "type check_split = ['1:2' extends `${infer A extends number}:${infer B}` ? A : 0, 1];",
    "Both<check_split[0], 1>"],
  // Both compilers can parse the pattern but they may split a surrogate
  // pair differently. type-template-boundary.mjs checks the exact output.
  ["splitPrefix", "type check_split = ['📦' extends `\\uD83D${infer R}` ? R : false, false];",
    "Yes<check_split[0], string | false>"],
  ["splitSuffix", "type check_split = ['📦' extends `${infer L}\\uDCE6` ? L : false, false];",
    "Yes<check_split[0], string | false>"],
  ["splitMidLow", "type check_split = ['📦' extends `${infer L}\\uDCE6${infer R}` ? L : false, false];",
    "Yes<check_split[0], string | false>"],
  ["splitMidHigh", "type check_split = ['📦' extends `${infer L}\\uD83D${infer R}` ? R : false, false];",
    "Yes<check_split[0], string | false>"],
  ["broadStringCase", "type check_case = [Uppercase<string>, string];", "No<string, check_case[0]>"],
  ["stringCaseSigma", "type check_case = [Lowercase<'AΣ'>, 'aς'];", "Both<check_case[0], check_case[1]>"],
  ["stringCaseUnion", "type check_case = [Uppercase<'a'|'Δ'>, 'A'|'Δ'];", "Both<check_case[0], check_case[1]>"],
  ["stringCaseForward", "type check_case = [Capitalize<'a'>, 'a']; type Capitalize<T> = T;",
    "Both<check_case[0], 'a'>"],
  // A supplementary letter can be treated as a code point or as two
  // UTF-16 units. The separate type-case-boundary.mjs checks both outputs.
  ["stringCaseDeseret", "type check_case = [Capitalize<'𐐨xx'>, Uncapitalize<'𐐀xx'>];",
    "Yes<check_case[0] | check_case[1], '𐐀xx' | '𐐨xx'>"],
  // A new statement starts where a type alias cannot take a postfix
  // bracket across a line terminator. The compiler accepts each file.
  ["asiTuple", "type A = [1,2]\n[0]; export type check_bad = [A, 1];",
    "No<check_bad[0], check_bad[1]>"],
  ["asiArray", "type A = string\n[]; export type check_bad = [A, string[]];",
    "No<check_bad[0], check_bad[1]>"],
  ["asiAlias", "type A = Readonly<[1,2]>\n[\"length\"]; export type check_bad = [A, 2];",
    "No<check_bad[0], check_bad[1]>"],
  ["asiBlock", "type A = Partial<ReadonlyArray<1>> /*marker\n*/ [0]; export type check_bad = [A, 1 | undefined];",
    "No<check_bad[0], check_bad[1]>"],
  ["asiLine", "type A = \"abc\" //break\n[\"length\"]; export type check_bad = [A, number];",
    "No<check_bad[0], check_bad[1]>"],
  ["asiTemplate", "type A = `abc`\n[0]; export type check_bad = [A, string];",
    "No<check_bad[1], check_bad[0]>"],
  ["asiCarriage", "type A = ([1,2])\r[0]; export type check_bad = [A, 1];",
    "No<check_bad[0], check_bad[1]>"],
  ["asiObject", "type A = { x: 1 }\u2028[\"x\"]; export type check_bad = [A, 1];",
    "No<check_bad[0], check_bad[1]>"],
  ["asiParagraph", "type A = 'abc' /*a*/ \u2029 /*b*/ [0]; export type check_bad = [A, string];",
    "No<check_bad[1], check_bad[0]>"],
  ["arrayNegative", "type check_index = [number[][-1], number];", "Both<check_index[0], number>"],
  ["arrayFraction", "type check_index = [number[]['1.5'], number];", "Both<check_index[0], number>"],
  ["mixedIndex", "type check_index = [(string[] | {id: 1})[never], never];", "Both<check_index[0], never>"],
  ["sequenceMethods", "type check_index = [string[]['push'], unknown];", "No<unknown, check_index[0]>"],
  ["sequenceKeyof", "type check_index = [keyof readonly [1], 'length'];", "Yes<'length', check_index[0]>"],
  // When a projection is evaluated before instantiation, T can supply
  // undefined again even after a '-?' operation. Both compilers check
  // the actual result in every case, including delayed projections.
  ["openRequired", "type G<T> = Required<{x?: T}>['x']; type check_order = [G<undefined>, never];",
    "Both<check_order[0], undefined>"],
  ["openHandwritten", "type R<T> = { [P in keyof T]-?: T[P] }; type G<T> = R<{x?: T}>['x']; type check_order = [G<undefined>, never];",
    "Both<check_order[0], undefined>"],
  ["openDelayed", "type R<T> = { [P in keyof T]-?: T[P] }; type G<T> = R<{x?: T}>; type check_order = [G<undefined>['x'], never];",
    "Both<check_order[0], never>"],
  ["openMapped", "type A = {x?: 1}; type G<T> = { [P in keyof A]-?: T }; type B<T> = G<T>['x']; type check_order = [B<undefined>, never];",
    "Both<check_order[0], undefined>"],
  ["openNested", "type A<U> = { x?: U }; type R<X> = { +readonly [P in keyof X] - /*x*/ ? : X[P]; }; type G<T> = R<A<T>>['x']; type check_order = [G<1 | undefined>, 1];",
    "Both<check_order[0], 1 | undefined>"],
  ["openProjection", "type G<T> = Required<Partial<{x: T}>>['x']; type check_order = [G<1 | undefined>, 1];",
    "Both<check_order[0], 1 | undefined>"],
  ["openConditional", "type G<T> = Required<{x?: T}>['x']; type check_order = [G<undefined> extends never ? true : false, true];",
    "Both<check_order[0], false>"],
  ["openInfer", "type check_order = [undefined extends infer U ? Required<{ x?: U }>['x'] : 0, never];",
    "Both<check_order[0], undefined>"],
  ["openMappedIndex", "type A = {x?: 1}; type check_order = [undefined extends infer U ? { [P in keyof A]-?: U }['x'] : 0, never];",
    "Both<check_order[0], undefined>"],
  ["openKey", "type R<T> = { [P in keyof T]-?: T[P] }; type G = { [K in 'x']: R<{x?: K}>['x'] }; type check_order = [G['x'], 'x'];",
    "Both<check_order[0], 'x'>"],
  // The index transformation of Required is not safely commutative
  // with substitution. An open argument can later supply undefined.
  ["orderArray", "type G<T> = Required<Partial<T[]>>; type check_x = [G<undefined>, never[]];",
    "Both<check_x[0], undefined[]>"],
  ["orderArrayCopy", "type R<T> = { [P in keyof T]-?: T[P] }; type G<T> = R<ReadonlyArray<T>>; type check_x = [G<1 | undefined>, readonly 1[]];",
    "Both<check_x[0], ReadonlyArray<1 | undefined>>"],
  ["orderArrayElement", "type E<T> = T extends ReadonlyArray<infer V> ? V : never; type G<T> = E<Required<T[]>>; type check_x = [G<undefined>, never];",
    "Both<check_x[0], undefined>"],
  ["orderArrayWrapper", "type R<T> = { [P in keyof T]-?: T[P] }; type A<T> = (T | undefined)[]; type G<T> = R<A<T>>; type check_x = [G<1 | undefined>, 1[]];",
    "Both<check_x[0], (1 | undefined)[]>"],
  ["orderTuple", "type G<T> = Required<[T | undefined]>; type check_x = [G<1>, [1]];",
    "Both<check_x[0], [1 | undefined]>"],
  // A key-renamed map can lose tuple and array behavior even when its
  // label expression is the identity. It does not add mutable methods.
  ["identityRemap", "type M<T> = { -readonly [P in keyof T as P]: T[P] }; type check_x = [M<readonly number[]>, number[]];",
    "No<check_x[0], check_x[1]>"],
  ["tupleRemap", "type M<T> = { -readonly [P in keyof T as P]: T[P] }; type check_x = [M<readonly [1]>, [1]];",
    "No<check_x[0], check_x[1]>"],
  ["clearArray", "type M<T> = { [P in keyof T as never]: T[P] }; type check_x = [M<number[]>, {}];",
    "Both<check_x[0], check_x[1]>"],
  ["shadowArray", "type ReadonlyArray<T> = T; type check_x = [ReadonlyArray<1>, 1];",
    "Both<check_x[0], check_x[1]>"],
  ["shadowReadonly", "type check_x = [Readonly<1[]>, 1[]]; type Readonly<T> = T;",
    "Both<check_x[0], check_x[1]>"],
  ...["{ id?: true } | { id?: false }", "{ id: 1 } | { id?: 2 }"].map((t, i) => ["utilitySplit" + i,
    "type A = " + t + "; type check_split = [Required<Partial<A>>, A];",
    "No<check_split[1], check_split[0]>"]),
  ["shadowLibrary", "type check_forward = [Partial<{id: 1}>, 2]; type Partial<T> = 2;",
    "Both<check_forward[0], check_forward[1]>"],
  ["orphanLibrary", "type Partial_ensures<T extends never> = never;",
    "Both<Partial_ensures<never>, never>"],
  ["optionalTuple", "type check_tuple = [Partial<[1]>, [1]];", "No<check_tuple[0], check_tuple[1]>"],
  ["optionalUnion", "type check_tuple = [Partial<readonly [1] | number[]>, readonly [1] | (number | undefined)[]];",
    "No<check_tuple[0], check_tuple[1]>"],
  ["derivedElement", "type Widen<T> = { [P in keyof T]: T[P] | undefined }; type check_x = [Widen<number[]>, (number | undefined)[]];",
    "Both<check_x[0], check_x[1]>"],
  ["copiedIndex", "type Labels<T> = { [P in keyof T]: P }; type check_x = [Labels<[1]>, ['0']];",
    "Both<check_x[0], check_x[1]>"],
  ["utilityMixed", "type check_mix = [Pick<{id:1} | {id?:2}, 'id'>, {id?:1|2}];",
    "Both<check_mix[0], check_mix[1]>"],
  ["utilityReadonly", "type check_mix = [Omit<{readonly id:1} | {id:2}, never>, {id:1|2}];",
    "Both<check_mix[0], check_mix[1]>"],
  ["libraryWideKey", "type check_open = [Record<string, 1>, {id:1}];", "Both<check_open[0]['id'], 1>"],
  ["libraryNever", "type check_bottom = [Pick<never, 'x'>, {x:never}];",
    "Both<check_bottom[0], check_bottom[1]>"],
  ["utilityUnknown", "type check_nullable = [NonNullable<unknown>, 1];", "Yes<1, check_nullable[0]>"],
  ["mixedOptional", "type A = { a?: 1; b: 2 }; type Group = { [K in keyof A as 'all']: A[K] };",
    "Both<Group, { all?: 1 | 2 }>"],
  ["mixedReadonly", "type A = { readonly a:1; b:2 }; type Group = { [K in keyof A as 'all']: A[K] };",
    "Both<Group, { readonly all: 1 | 2 }>"],
  ["unknownUnion", "type check_unknown = [unknown, {} | undefined | null];",
    "Both<check_unknown[0], check_unknown[1]>"],
  ["emptyObject", "type check_empty = [1, {}];", "Yes<check_empty[0], check_empty[1]>"],
  ["inferPrimitive", "type check_infer = [string extends {length: infer X} ? X : false, number];",
    "Both<check_infer[0], check_infer[1]>"],
  ["inferInherited", "type check_infer = [{id:1} extends {valueOf: infer X} ? true : false, true];",
    "Both<check_infer[0], check_infer[1]>"],
  ["inferOptional", "type check_infer = [{id?: 1 | undefined} extends {id?: infer V} ? V : 0, 1];",
    "Both<check_infer[0], check_infer[1]>"],
  ...objectMembers.map(key => ["prototype-" + key,
    "type check_proto = [{ id: 1 } extends { " + key + ": unknown } ? true : false, false];",
    "Both<check_proto[0], true>"]),
  ...objectMembers.map(key => ["optional-prototype-" + key,
    "type check_proto = [{ id: 1 }, { id: 1; " + key + "?: unknown }];",
    "Both<check_proto[0], check_proto[1]>"]),
  ["lockedOptional", "type check_all = [[{ id: 1 } | { id: 2 }] extends [{ id: number; tag?: false }] ? 1 : 0, 1];",
    "Both<check_all[0], 1>"],
  ["alternativeOptional", "type Via<T> = T extends { x?: 1 } | { y?: 2 } ? 1 : 0; type check_one = [Via<{}>, 1];",
    "Both<check_one[0], 1>"],
  ["extractAlternatives", "type check_choice = [Extract<{}, { x?: 1 } | { y?: 2 }>, {}];",
    "Both<check_choice[0], {}>"],
  ["optionalInherited", "type check_omit = [Exclude<{ x: 1 }, { x: 1; valueOf?: unknown }>, never];",
    "Both<check_omit[0], never>"],
  ["boundInherited", "type Bound<T extends { x: 1; toString?: unknown }> = T; type check_bound = [Bound<{ x: 1 }>, { x: 1 }];",
    "Both<check_bound[0], check_bound[1]>"],
  ["conditionalAccess", "type Read<T> = T extends { id: 1; tag?: string } ? T['tag'] : never; type check_missing = [Read<{id: 1}>, unknown];",
    "Both<check_missing[0], unknown>"],
  ["boundAccess", "type Read<T extends { id: 1; tag?: string }> = T['tag']; type check_missing = [Read<{id: 1}>, unknown];",
    "Both<check_missing[0], unknown>"],
  ["boundBridge", "type R<T extends { y?: 2 }> = T; type Bridge<T extends {}> = R<T>; type check_link = [keyof Bridge<{ x?: 1 }>, 'x'];",
    "Both<check_link[0], 'x'>"],
  ["missingUnion", "type check_union = [{ id: 1 } | { id: 2 }, { id: number; extra?: false }];",
    "Yes<check_union[0], check_union[1]>"],
  ["homomorphic", "type Id<T> = T; type Copy<T> = { [K in keyof Id<T>]: T[K] }; type check_hidden = [Copy<{ x: 1 } | { y: 2 }>, { x: 1 } | { y: 2 }];",
    "Both<check_hidden[0], check_hidden[1]>"],
  ["concrete", "type A = { id?: 1 } | { id: 2 }; type check_keys = [{ [K in keyof A]: A[K] }, { id?: 1 | 2 }];",
    "Both<check_keys[0], check_keys[1]>"],
  ["keys", "type Outer = { id: 1 }; type check_dep<Outer extends 'x', K extends keyof Outer> = [K | 'id', 'id'];",
    "No<check_dep<'x','length'>[0], check_dep<'x','length'>[1]>"],
  ["builtin", "type check_length = [string, { length: number }];",
    "Yes<check_length[0], check_length[1]>"],
  ["record", "type check_split = [{ kind: boolean }, { kind: true } | { kind: false }];",
    "Yes<check_split[0], check_split[1]>"],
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
  "type Both<A, B> = [A] extends [B] ? [B] extends [A] ? true : false : false;",
];
let count = 0, rejected = 0, tests = 0;
function inspect(index, source, rows) {
  const lines = [source.text, ...assertions];
  if (index === 0) {
    const keys = objectMembers.map(name => JSON.stringify(name)).join(" | ");
    lines.push("type Probe" + tests++ + " = Verify<Both<keyof Object, " + keys + ">>;");
  }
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
      // The fallback of ReturnType can be any, which is assignable both
      // ways with most types. Test independently for that loss of precision.
      if (source.stem.startsWith("functionUtilities") || source.stem.startsWith("typeQuery"))
        lines.push("type Probe" + tests++ + " = Verify<0 extends (1 & " + a + ") ? false : true>;");
      // Validate both computed types against their original source
      // aliases as well as each direction between the aliases.
      assert(a, result, true);
      assert(result, a, true);
      assert(b, wanted, true);
      assert(wanted, b, true);
      assert(a, b, fwd === "true");
      assert(b, a, rev === "true");
      const verdict = fwd === "true" && rev === "true";
      lines.push("type Probe" + tests++ + " = Verify<Both<Both<" + a + ", " + b + ">, " + verdict + ">>;");
      if (!verdict) {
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
