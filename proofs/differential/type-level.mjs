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
const helpers = [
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
for (const list of [scalar, containers, records, optional]) {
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
  ...["{ id?: true } | { id?: false }", "{ id: 1 } | { id?: 2 }"].map((t, i) => ["utilitySplit" + i,
    "type A = " + t + "; type check_split = [Required<Partial<A>>, A];",
    "No<check_split[1], check_split[0]>"]),
  ["shadowLibrary", "type check_forward = [Partial<{id: 1}>, 2]; type Partial<T> = 2;",
    "Both<check_forward[0], check_forward[1]>"],
  ["orphanLibrary", "type Partial_ensures<T extends never> = never;",
    "Both<Partial_ensures<never>, never>"],
  ["libraryPrimitive", "type check_string = [Readonly<string>, string];", "Both<check_string[0], string>"],
  ["libraryArray", "type check_array = [Readonly<number[]>, readonly number[]];",
    "Both<check_array[0], check_array[1]>"],
  ["libraryTuple", "type check_tuple = [Required<[1]>, [1]];", "Both<check_tuple[0], [1]>"],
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
  ["weak", "type check_weak = [{ id?: 1 }, { name?: 1 }];", "No<check_weak[0], check_weak[1]>"],
  ["absent", "type check_missing = [{ id: 1 }, { id: 1; name?: 1 }];", "Yes<check_missing[0], check_missing[1]>"],
  ["homomorphic", "type Id<T> = T; type Copy<T> = { [K in keyof Id<T>]: T[K] }; type check_hidden = [Copy<{ x: 1 } | { y: 2 }>, { x: 1 } | { y: 2 }];",
    "Both<check_hidden[0], check_hidden[1]>"],
  ["concrete", "type A = { id?: 1 } | { id: 2 }; type check_keys = [{ [K in keyof A]: A[K] }, { id?: 1 | 2 }];",
    "Both<check_keys[0], check_keys[1]>"],
  ["mappedScalar", "type Copy<T> = { [K in keyof T]: T[K] }; type check_scalar = [Copy<string>, string];",
    "Both<check_scalar[0], check_scalar[1]>"],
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
