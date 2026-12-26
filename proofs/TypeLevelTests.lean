import TypeLevel

namespace Source.TypeLevel

set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

namespace Tests

private def conditionalTS := letters "type ElementOf<T> = T extends readonly (infer U)[] ? U : never;
type Unwrap<T> = T extends ReadonlyArray<infer T> ? T : T;
type Whole<T> = [T] extends [ReadonlyArray<infer E>] ? E : \"fallback\";
type Each<T> = T extends string ? T[] : never;
type Together<T> = [T] extends [string] ? T[] : never;

export type check_elements = [
    ElementOf<readonly [\"red\", 3n] | readonly number[] | string>,
    number | \"red\" | 3n
];
export type check_shadow = [Unwrap<readonly 1[] | false>, 1 | false];
export type check_empty = [ElementOf<never>, never];
export type check_no_candidate = [Whole<never>, unknown];
export type check_whole = [Whole<readonly string[] | number>, \"fallback\"];
export type check_dist = [Each<\"a\" | \"b\">, \"a\"[] | \"b\"[]];
export type check_kept = [Together<\"a\" | \"b\">, (\"a\" | \"b\")[]];

type Keep<T> = T extends null | undefined ? never : T;
export type Keep_ensures<T extends \"red\" | 3 | false | null | undefined> =
    T extends string | number | boolean ? T : never;
"

private def conditionalFaultTS := letters "type ElementOf<T> = T extends ReadonlyArray<infer U> ? U : never;

export type check_elements = [ElementOf<readonly [\"id\", 5n]>, \"id\"];
export type check_fallback = [ElementOf<boolean>, never];

type Joined<T> = [T] extends [never] ? never : [T] extends [\"x\"] ? 1 : 2;
export type Joined_ensures<T extends \"x\" | \"y\"> = T extends \"x\" ? 1 : 2;

export type check_widening = [\"narrow\", string];
"

example : ProgramCorrect conditionalTS := decide_iff.mp (by decide +kernel)

example : (read conditionalTS).map File.counts = some [1,1,1,1,1,1,1,32] := by decide +kernel

private def missing : Witness :=
  ⟨letters "check_elements",[],letters "\"id\" | 5n",letters "\"id\"",false,letters "5n"⟩

private def mixed : Witness :=
  ⟨letters "Joined",[letters "\"x\" | \"y\""],letters "2",letters "1 | 2",true,letters "1"⟩

private def widened : Witness :=
  ⟨letters "check_widening",[],letters "\"narrow\"",letters "string",true,letters "string"⟩

private theorem verdicts :
    (read conditionalFaultTS).map File.verdicts =
      some [some missing,none,some mixed,some widened] := by decide +kernel

example : ∃ f, Corresponds conditionalFaultTS f ∧
    CounterexampleAt conditionalFaultTS f 0 missing ∧ CorrectAt conditionalFaultTS f 1 ∧
    CounterexampleAt conditionalFaultTS f 2 mixed ∧ ¬CorrectAt conditionalFaultTS f 2 ∧
    CounterexampleAt conditionalFaultTS f 3 widened ∧ ¬ProgramCorrect conditionalFaultTS := by
  obtain ⟨f,parsed,observed⟩ := Option.map_eq_some_iff.mp verdicts
  have h := read_iff.mp parsed
  refine ⟨f,h,h.exposesAt ?_,h.correctAt ?_,h.exposesAt ?_,h.refutedAt (w := mixed) ?_,
    h.exposesAt ?_,h.refutedProgram (w := widened) (i := 3) ?_⟩ <;> rw [observed] <;> rfl

-- Two independent parameters cover (never, never), each singleton,
-- both full unions, and all mixed choices.
private def parametersTS := letters "type Pair<T extends 'a' | 'b', U extends boolean> = [T, U];
type Pair_ensures<K, V> = [K, V];
type check_zero<T extends never> = [T, never];
"

example : ProgramCorrect parametersTS := decide_iff.mp (by decide +kernel)
example : (read parametersTS).map File.counts = some [16,1] := by decide +kernel

private def rejects (s : String) := (read (letters s)).isNone

example : rejects "type Spec = 1;" = true := by decide +kernel
example : rejects "type check_any = [any, string];" = true := by decide +kernel
example : rejects "type check_open<T extends string> = [T, T];" = true := by decide +kernel
example : rejects "type check_big<T extends 0|1|2|3|4|5|6|7|8|9|10> = [T, T];" = true := by decide +kernel
example : rejects "type Orphan_ensures = 1;" = true := by decide +kernel
example : rejects "type check_bad = [1,1]; type check_bad = [2,2];" = true := by decide +kernel
example : rejects "type check_bad = [1,1]; const x = 1;" = true := by decide +kernel
example : rejects "type F<T> = F<T>; type check_bad = [F<1>,1];" = true := by decide +kernel
example : rejects "type F<T> = T extends infer U ? U : U; type check_bad = [F<1>,1];" = true := by decide +kernel
example : rejects "type F<X> = X; type check_bad<T extends 0> = [F<T> extends 0 ? 1 : 2, 1];" =
    true := by decide +kernel
example : rejects "type check_split = [[boolean], [true] | [false]];" = true := by decide +kernel
example : rejects "type check_num = [9007199254740992,9007199254740992];" = true := by decide +kernel

-- Distinct code points and explicitly escaped surrogate pairs have
-- the same UTF-16 spelling. A lone surrogate remains printable.
example : ProgramCorrect (letters "type check_utf = ['😀', '\\uD83D\\uDE00'];") :=
  decide_iff.mp (by decide +kernel)
example : Atom.render (.str [0xd800,34,92]) = letters "\"\\uD800\\\"\\\\\"" := by decide +kernel


private def templateTS := letters "type EventName<T extends string> = `on:${T}!`;
type Payload<T> = T extends `on:${infer K}!` ? K : never;
type Whole<T> = [T] extends [`on:${infer K}!`] ? K : \"other\";

export type check_product = [
    `${\"item\" | \"tag\"}-${1 | 2n}`,
    \"item-1\" | \"item-2\" | \"tag-1\" | \"tag-2\"
];
export type check_empty = [`empty:${never}`, never];
export type check_primitives = [`${boolean}:${null}:${undefined}`,
    \"false:null:undefined\" | \"true:null:undefined\"];
export type check_pattern = [Payload<\"on:red!\" | \"on:!\" | \"other\" | false>, \"red\" | \"\"];
export type check_locked = [Whole<\"on:a!\" | \"other\">, \"other\"];
export type check_no_candidate = [Whole<never>, string];
export type check_match = [Whole<EventName<\"red\" | \"blue\">>, \"red\" | \"blue\"];

type Roundtrip<T extends \"id\" | \"name\" | \"📦\" | \"\"> = Payload<EventName<T>>;
export type Roundtrip_ensures<T> = T;
"

private def templateFaultTS := letters "type EventName<T extends string> = `on:${T}!`;
type Payload<T> = T extends `on:${infer K}!` ? K : never;

export type check_actual = [Payload<EventName<\"id\" | \"📦\">>, \"id\"];
export type check_overlap = [\"ab\" extends `a${infer X}ab` ? X : never, never];
type Tag<T extends \"id\" | \"name\"> = `on:${T}!`;
export type Tag_ensures<T extends \"id\" | \"name\"> = `on:${T}`;
"

example : ProgramCorrect templateTS := decide_iff.mp (by decide +kernel)
example : (read templateTS).map File.counts = some [1,1,1,1,1,1,1,16] := by decide +kernel

private def astral : Witness :=
  ⟨letters "check_actual",[],letters "\"id\" | \"\\uD83D\\uDCE6\"",letters "\"id\"",false,
    letters "\"\\uD83D\\uDCE6\""⟩
private def marked : Witness :=
  ⟨letters "Tag",[letters "\"name\""],letters "\"on:name!\"",letters "\"on:name\"",false,
    letters "\"on:name!\""⟩

example : (read templateFaultTS).map File.verdicts = some [some astral,none,some marked] := by
  decide +kernel

private def splitTS := letters r#"type PathParts<T> = T extends `${infer Dir}/${infer Tail}` ? [Dir, Tail] : never;
type Locked<T> = [T] extends [`${infer Dir}/${infer Tail}`] ? [Dir, Tail] : false;
type Segments<T> = T extends `${infer K}/${infer K}` ? K : never;
type First<T> = T extends `${infer H}${infer Rest}` ? [H, Rest] : never;
type Adjacent<T> = [T] extends [`${infer H}${infer Rest}`] ? [H, Rest] : false;
type Tagged<T> = T extends `<${infer A}aa${infer B}>` ? [A, B] : "no";
type Slashes<T> = T extends `${infer A}/${infer B}/` ? [A, B] : "no";

export type check_path = [PathParts<"a/b/c">, ["a", "b/c"]];
export type check_empty = [PathParts<"/">, ["", ""]];
export type check_overlap = [Tagged<"<aaaa>">, ["", "aa"]];
export type check_affix = [Slashes<"a/">, "no"];
export type check_last = [Slashes<"a//">, ["a", ""]];
export type check_merge = [Segments<"a/b">, "a" | "b"];
export type check_join = [Locked<"a/b" | "c/d">, ["a" | "c", "b" | "d"]];
export type check_whole = [Locked<"a/b" | "other">, false];
export type check_none = [Locked<never>, [string, string]];
export type check_no_letters = [Adjacent<never>, [never, never]];
export type check_missing = [First<"">, never];
export type check_unit = [First<"あ">, ["あ", ""]];
export type check_pair = [First<"📦ok">, ["📦", "ok"]];
export type check_isolated = [First<"\uD83Dx">, ["\uD83D", "x"]];
export type check_shadow = ["x:y" extends `${infer A}:${infer B}` ? B : "no", "y"];

type Directory<T extends "a/b" | "c/d" | "a/b/c" | "other"> =
    T extends `${infer D}/${infer R}` ? D : never;
export type Directory_ensures<T> =
    (T extends "a/b" | "a/b/c" ? "a" : never) | (T extends "c/d" ? "c" : never);
"#

private def splitFaultTS := letters r#"type PathParts<T> = T extends `${infer Dir}/${infer Tail}` ? [Dir, Tail] : never;
type First<T> = T extends `${infer H}${infer Rest}` ? H : false;
type Segments<T> = T extends `${infer K}/${infer K}` ? K : never;

export type check_late = [PathParts<"a/b/c">, ["a/b", "c"]];
export type check_first = [First<"📦ok">, "\uD83D"];
export type check_merge = [Segments<"a/b">, "a"];
export type check_empty = [First<"">, ""];
export type check_separator = [PathParts<"ab">, never];

type Last<T extends "x/y" | "x/y/z"> =
    T extends `${infer D}/${infer R}` ? R : never;
export type Last_ensures<T> = T extends "x/y" ? "y" : "z";
"#

set_option maxHeartbeats 6000000 in
example : ProgramCorrect splitTS := decide_iff.mp (by decide +kernel)

set_option maxHeartbeats 6000000 in
example : (read splitTS).map File.counts =
    some [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,16] := by decide +kernel

private def firstBar : Witness :=
  ⟨letters "check_late",[],letters "[\"a\", \"b/c\"]",letters "[\"a/b\", \"c\"]",false,
    letters "[\"a\", \"b/c\"]"⟩
private def firstUnit : Witness :=
  ⟨letters "check_first",[],letters "\"\\uD83D\\uDCE6\"",letters "\"\\uD83D\"",false,
    letters "\"\\uD83D\\uDCE6\""⟩
private def combined : Witness :=
  ⟨letters "check_merge",[],letters "\"a\" | \"b\"",letters "\"a\"",false,letters "\"b\""⟩
private def emptyHead : Witness :=
  ⟨letters "check_empty",[],letters "false",letters "\"\"",false,letters "false"⟩
private def tailText : Witness :=
  ⟨letters "Last",[letters "\"x/y/z\""],letters "\"y/z\"",letters "\"z\"",false,
    letters "\"y/z\""⟩

private theorem splitWitnesses : (read splitFaultTS).map File.verdicts =
    some [some firstBar,some firstUnit,some combined,some emptyHead,none,some tailText] := by
  decide +kernel

example : ∃ f, Corresponds splitFaultTS f ∧ CorrectAt splitFaultTS f 4 ∧
    CounterexampleAt splitFaultTS f 5 tailText ∧ ¬ProgramCorrect splitFaultTS := by
  obtain ⟨f,parsed,results⟩ := Option.map_eq_some_iff.mp splitWitnesses
  have h := read_iff.mp parsed
  refine ⟨f,h,h.correctAt ?_,h.exposesAt ?_,h.refutedProgram (i := 5) (w := tailText) ?_⟩ <;>
    rw [results] <;> rfl

-- A literal fragment may not force an edge inside a surrogate pair.
example : rejects r#"type check_x = ['📦' extends `\uD83D${infer R}` ? R : false,false];"# =
    true := by decide +kernel
example : rejects r#"type check_x = ['📦' extends `${infer L}\uDCE6` ? L : false,false];"# =
    true := by decide +kernel
example : rejects r#"type check_x = ['📦' extends `${infer L}\uDCE6${infer R}` ? L : false,false];"# =
    true := by decide +kernel
example : rejects r#"type check_x = ['📦' extends `${infer L}\uD83D${infer R}` ? R : false,false];"# =
    true := by decide +kernel

-- The whole literal can be the delimiter.
example : ProgramCorrect (letters r#"type check_x = [
  'A📦B📦C' extends `${infer L}📦${infer R}` ? [L,R] : false, ['A','B📦C']];"#) :=
  decide_iff.mp (by decide +kernel)

-- Type argument punctuation may be separated by trivia, including
-- next to the '=' of a generic type declaration.
example : ProgramCorrect (letters "type F<T extends string> /* before\n */ = `x${T}`;
type check_trivia = [F<'{' | '}'>, 'x{' | 'x}'];") := decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "type check_escape = [`\\${raw}\r\n${'x'}`, '${raw}\\nx'];") :=
  decide_iff.mp (by decide +kernel)
example : rejects "type check_pattern = [`foo${string}`, string];" = true := by decide +kernel
example : rejects "type check_nested = [`a${`x`}`, 'ax'];" = true := by decide +kernel
example : rejects "type check_large = [`a${boolean}${boolean}${boolean}${boolean}${boolean}${boolean}${boolean}${boolean}`, 'a'];" =
    true := by decide +kernel

-- A same-named outer alias is shadowed throughout the type parameter
-- list. The real instantiation check_dep<2,2> would contradict the
-- assertion, so admitting only subsets of the outer Bound is unsound.
example : rejects "type Bound = 1;
type check_dep<Bound extends 1|2, X extends Bound> = [X|1,1];" = true := by decide +kernel
example : rejects "type Bound = 1;
type check_forward<X extends Bound, Bound extends 1|2> = [X|1,1];" = true := by decide +kernel
example : ProgramCorrect (letters "type Bound = 1;
type check_shadow<Bound extends 1|2> = [Bound,Bound];") := decide_iff.mp (by decide +kernel)

private def tupleInferenceTS := letters "type First<T> = T extends readonly [infer Head, ...unknown[]] ? Head : never;
type Tail<T> = T extends readonly [unknown, ...infer Rest] ? Rest : never;
type Last<T> = T extends readonly [...unknown[], infer End] ? End : never;
type Middle<T> = T extends readonly [unknown, ...infer Rest, unknown] ? Rest : never;
type Swap<T> = T extends readonly [infer A, infer B] ? [B, A] : never;
type Edges<T> = T extends readonly [infer E, ...unknown[], infer E] ? E : never;
type Mutable<T> = T extends [infer X, ...unknown[]] ? X : false;
type Fixed<T> = [T] extends [readonly [infer A, infer B]] ? [A, B] : never;
type Locked<T> = [T] extends [readonly [unknown, ...infer Rest]] ? Rest : never;
type All<T> = [T] extends [readonly [...infer Rest]] ? Rest : never;
type IsOne<T> = T extends [1] ? true : false;

export type check_first = [First<readonly [1, 2] | [\"a\"] | number[]>, 1 | \"a\"];
export type check_tail = [Tail<readonly [\"x\", 2, false]>, [2, false]];
export type check_last = [Last<readonly [null, \"end\"]>, \"end\"];
export type check_single = [Tail<readonly [0]>, []];
export type check_middle = [Middle<[0, 1, 2, 3]>, [1, 2]];
export type check_edges = [Edges<readonly [\"a\", \"b\", \"c\"]>, \"a\" | \"c\"];
export type check_readonly = [Mutable<readonly [1]>, false];
export type check_array = [First<readonly string[]>, never];
export type check_swap = [Swap<readonly [1, 2] | [3, 4]>, [2, 1] | [4, 3]];
export type check_fixed = [Fixed<readonly [1, 2] | [3, 4]>, [1 | 3, 2 | 4]];
export type check_rest = [Locked<[0, 1, 2] | readonly [3, 4]>, [1, 2] | [4]];
export type check_unknown = [Fixed<never>, [unknown, unknown]];
export type check_uncertain = [Locked<never>, unknown[]];
export type check_reduced = [IsOne<All<readonly [1] | [number]>>, false];
export type check_unreduced = [IsOne<[1] | [number]>, boolean];

type Take<T extends \"red\" | \"blue\" | 0> = First<readonly [T, null]>;
export type Take_ensures<T> = T;
"

private def tupleInferenceFaultTS := letters "type Head<T> = T extends readonly [infer A, ...unknown[]] ? A : never;
type Tail<T> = T extends readonly [unknown, ...infer Rest] ? Rest : never;
type Mutable<T> = T extends [infer A, ...unknown[]] ? A : \"blocked\";

export type check_readonly = [Mutable<readonly [1]>, 1];
export type check_empty = [Tail<readonly [1]>, []];
export type check_mismatch = [Tail<readonly [1, 2, 3]>, readonly [2, 3]];

type Take<T extends \"x\" | \"y\"> = Head<readonly [T, true]>;
export type Take_ensures<T> = T extends \"x\" ? T : never;
"

example : ProgramCorrect tupleInferenceTS := decide_iff.mp (by decide +kernel)
example : (read tupleInferenceTS).map File.counts =
    some [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8] := by decide +kernel

private def locked : Witness :=
  ⟨letters "check_readonly",[],letters "\"blocked\"",letters "1",false,letters "\"blocked\""⟩
private def mutable : Witness :=
  ⟨letters "check_mismatch",[],letters "[2, 3]",letters "readonly [2, 3]",true,
    letters "readonly [2, 3]"⟩
private def missingCase : Witness :=
  ⟨letters "Take",[letters "\"y\""],letters "\"y\"",letters "never",false,letters "\"y\""⟩

example : (read tupleInferenceFaultTS).map File.verdicts =
    some [some locked,none,some mutable,some missingCase] := by decide +kernel

example : rejects "type check_mixed = [[1, 2] extends [infer X, ...infer X] ? X : never, 1];" =
    true := by decide +kernel
example : rejects "type check_rest = [[1, 2] extends [...infer X, ...infer Y] ? X : never, 1];" =
    true := by decide +kernel
example : rejects "type check_slot = [[1] extends [infer X extends number] ? X : never, 1];" =
    true := by decide +kernel
example : ProgramCorrect (letters "type Peel<T> = T extends [infer T, ...unknown[]] ? T : T;
type check_shadow = [Peel<[1, 2] | 'fallback'>, 1 | 'fallback'];") :=
  decide_iff.mp (by decide +kernel)

private def recordsTS := letters "type Profile = {
    readonly id: bigint;
    name: string;
    active: boolean;
    \"data-key\": 0 | 1;
};

type EventInfo = { kind: \"ok\"; value: 2; privateField: string } | { kind: \"error\"; value: -1 };
type Old = { then: false };
type Keys<Old> = keyof Old;
type Values<T> = T[keyof T];
type ValueIfPresent<T> = T extends { value: unknown } ? T[\"value\"] : never;

export type check_keys = [keyof Profile, \"name\" | \"data-key\" | \"active\" | \"id\"];
export type check_known = [Profile[\"active\" | \"data-key\"], boolean | 0 | 1];
export type check_common = [keyof EventInfo, \"kind\" | \"value\"];
export type check_values = [Values<EventInfo>, 2 | -1 | \"error\" | \"ok\"];
export type check_readonly = [{ readonly id: 1 }, { id: 1 }];
export type check_narrow = [ValueIfPresent<EventInfo | Profile>, -1 | 2];
export type check_shadow = [Keys<{ now: true }>, \"now\"];
export type check_empty = [Profile[never], never];
export type check_never = [keyof never, string | number | symbol];
export type check_unknown = [keyof unknown, never];
export type check_template = [`set:${keyof EventInfo}`, \"set:value\" | \"set:kind\"];

type Lookup<K extends keyof Profile> = Profile[K];
export type Lookup_ensures<K extends keyof Profile> =
    K extends \"name\" ? string :
    K extends \"id\" ? bigint :
    K extends \"active\" ? boolean : 0 | 1;
"

private def recordsFaultTS := letters "type A = { readonly id: 1; left: \"a\" };
type B = { readonly id: 2; right: \"b\" };

export type check_common = [keyof (A | B), \"id\" | \"left\"];
export type check_index = [(A | B)[\"id\"], 1 | 2];
export type check_extra = [A, { id: number }];

type Table = { ok: true; retries: 0 | 1 };
type Field<K extends keyof Table> = Table[K];
export type Field_ensures<K extends keyof Table> = K extends \"ok\" ? true : 0;
"

example : ProgramCorrect recordsTS := decide_iff.mp (by decide +kernel)
example : (read recordsTS).map File.counts =
    some [1,1,1,1,1,1,1,1,1,1,1,16] := by decide +kernel

private def extraKey : Witness :=
  ⟨letters "check_common",[],letters "\"id\"",letters "\"id\" | \"left\"",true,letters "\"left\""⟩
private def extraField : Witness :=
  ⟨letters "check_extra",[],letters "{ readonly \"id\": 1; \"left\": \"a\" }",
    letters "{ \"id\": number }",true,letters "{ \"id\": number }"⟩
private def missedValue : Witness :=
  ⟨letters "Field",[letters "\"retries\""],letters "0 | 1",letters "0",false,letters "1"⟩
example : (read recordsFaultTS).map File.verdicts =
    some [some extraKey,none,some extraField,some missedValue] := by decide +kernel

example : ProgramCorrect (letters "type Data = { value: false };
type Read<Data extends { value: unknown }> = Data['value'];
type check_shadow = [Read<{ value: 'yes' }>, 'yes'];") :=
  decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "type Item = { '😀': 1, readonly: true, dead: never, };
type check_utf = [Item['\\uD83D\\uDE00' | 'dead'], 1];") :=
  decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "type check_common = [({a: 1} | {b: 2})[never], never];
type check_unknown = [unknown[keyof unknown], never];
type check_never = [never[keyof never], never];") := decide_iff.mp (by decide +kernel)
example : rejects "type Item = { value: 1 };
type check_shadow<Item extends 'x', K extends keyof Item> = [K, K];" = true := by decide +kernel
example : rejects "type check_any = [unknown, {} | null | undefined];" = true := by decide +kernel
example : rejects "type check_index = [{[x: string]: 1}, {id:1}];" = true := by decide +kernel
example : rejects "type check_name = [{id:1; 'id':1}, {id:1}];" = true := by decide +kernel
example : rejects "type check_missing = [({id:1}|{name:'x'})['id'], 1];" = true := by decide +kernel
example : rejects "type check_builtin = [string, {length:number}];" = true := by decide +kernel
example : rejects "type check_flag = [{ok:boolean}, {ok:true}|{ok:false}];" = true := by decide +kernel

private def optionalAssignmentTS := letters "type Base = { id: 1 };
type Tagged = { readonly id: 1; tag?: \"tag\" };
type A = { x?: 1 };
type B = { y?: 2 };

export type check_omitted = [Base, Tagged];
export type check_weak_left = [A, {}];
export type check_weak_right = [{}, B];
export type check_overlap = [{ x?: 1; y?: 2 }, { x?: 1; z?: 3 }];
export type check_undefined = [{ x?: 1 | undefined }, { x?: 1; y?: never }];
export type check_utility = [Partial<Tagged>, Partial<Base>];

type View<T> = { id: T; readonly note?: \"old\" };
export type View_ensures<T extends 1 | 2 | undefined> = { readonly id: T; active?: boolean };
"

private def optionalAssignmentFaultTS := letters "type A = { x?: 1 };
type B = { y?: 2 };

export type check_disjoint = [A, B];
export type check_overlap = [{ x: 1 }, { x?: 1; y?: 2 }];
export type check_required = [{ x?: 1 }, { x?: 1; y: 2 }];
export type check_undefined = [{ x?: undefined }, { x?: 1; y?: 2 }];
export type check_empty = [A, {}];

type View<T> = { id: T; note?: 1 };
export type View_ensures<T extends \"x\" | \"y\"> = { id: Extract<T, \"x\">; tag?: 2 };
"

example : ProgramCorrect optionalAssignmentTS := decide_iff.mp (by decide +kernel)
example : (read optionalAssignmentTS).map File.counts =
    some [1,1,1,1,1,1,8] := by decide +kernel

private def weakDisjoint : Witness :=
  ⟨letters "check_disjoint",[],letters "{ \"x\"?: 1 }",
    letters "{ \"y\"?: 2 }",false,letters "{ \"x\"?: 1 }"⟩
private def weakOverlap : Witness :=
  ⟨letters "check_overlap",[],letters "{ \"x\": 1 }",
    letters "{ \"x\"?: 1; \"y\"?: 2 }",true,letters "{ \"x\"?: 1; \"y\"?: 2 }"⟩
private def absentRequired : Witness :=
  ⟨letters "check_required",[],letters "{ \"x\"?: 1 }",
    letters "{ \"x\"?: 1; \"y\": 2 }",false,letters "{ \"x\"?: 1 }"⟩
private def optionalUndefined : Witness :=
  ⟨letters "check_undefined",[],letters "{ \"x\"?: undefined }",
    letters "{ \"x\"?: 1; \"y\"?: 2 }",true,letters "{ \"x\"?: 1; \"y\"?: 2 }"⟩
private def optionalView : Witness :=
  ⟨letters "View",[letters "\"y\""],letters "{ \"id\": \"y\"; \"note\"?: 1 }",
    letters "{ \"id\": never; \"tag\"?: 2 }",false,letters "{ \"id\": \"y\"; \"note\"?: 1 }"⟩

private theorem optionalVerdicts : (read optionalAssignmentFaultTS).map File.verdicts =
    some [some weakDisjoint,some weakOverlap,some absentRequired,some optionalUndefined,
      none,some optionalView] := by decide +kernel

example : ∃ f, Corresponds optionalAssignmentFaultTS f ∧
    CounterexampleAt optionalAssignmentFaultTS f 0 weakDisjoint ∧
    CounterexampleAt optionalAssignmentFaultTS f 1 weakOverlap ∧
    CounterexampleAt optionalAssignmentFaultTS f 2 absentRequired ∧
    CounterexampleAt optionalAssignmentFaultTS f 3 optionalUndefined ∧
    CorrectAt optionalAssignmentFaultTS f 4 ∧
    CounterexampleAt optionalAssignmentFaultTS f 5 optionalView ∧
    ¬ProgramCorrect optionalAssignmentFaultTS := by
  obtain ⟨f,parsed,observed⟩ := Option.map_eq_some_iff.mp optionalVerdicts
  have h := read_iff.mp parsed
  refine ⟨f,h,h.exposesAt ?_,h.exposesAt ?_,h.exposesAt ?_,h.exposesAt ?_,h.correctAt ?_,
    h.exposesAt ?_,h.refutedProgram (w := weakDisjoint) (i := 0) ?_⟩ <;> rw [observed] <;> rfl

-- The extension compares single records without declared Object members.
example : rejects "type check_proto = [{id: 1}, {id: 1; toString?: unknown}];" =
    true := by decide +kernel
example : rejects "type check_other = [{valueOf: 1}, {valueOf: 1; id?: 1}];" =
    true := by decide +kernel
example : rejects "type check_union = [{id: 1} | {id: 2}, {id: number; extra?: false}];" =
    true := by decide +kernel
example : ProgramCorrect (letters "type check_weak = [{id?: 1} extends {name?: 1} ? 1 : 0, 0];") :=
  decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "type check_cut = [Exclude<{id: 1}, {id: 1; name?: 1}>, never];") :=
  decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "type Read<T extends {id: 1; name?: 1}> = T;
type check_constraint = [Read<{id: 1}>, {id: 1}];") :=
  decide_iff.mp (by decide +kernel)

private def optionalConditionsTS := letters "type Base = { id: 1 };
type Other = { message: \"other\" };
type Tagged = { id: 1; note?: string };
type Left = { x?: 1 };
type Right = { y?: 2 };
type Test<T> = T extends Tagged ? \"yes\" : \"no\";
type Whole<T> = [T] extends [Tagged] ? \"yes\" : \"no\";
type View<T extends Tagged> = keyof T;
type Keys<T> = T extends Tagged ? keyof T : never;
type Chain<T extends Left> = T extends Right ? true : false;

export type check_closed = [Base extends Tagged ? true : false, true];
export type check_each = [Test<Base | Other>, \"yes\" | \"no\"];
export type check_whole = [Whole<Base>, \"yes\"];
export type check_never = [Whole<never>, \"yes\"];
export type check_empty = [Test<never>, never];
export type check_extract = [Extract<Base | Other, Tagged>, Base];
export type check_exclude = [Exclude<Base | Other, Tagged>, Other];
export type check_saved = [View<Base>, \"id\"];
export type check_keys = [Keys<Base | Other>, \"id\"];
export type check_bridge = [Chain<{}>, true];
export type check_disjoint = [Chain<Left>, false];
export type check_overlap = [Chain<{ x?: 1; y?: 2 }>, true];
export type check_partition = [keyof Exclude<Left | {}, Right>, \"x\"];

type Selected<T> = [Extract<{ id: T }, Tagged>] extends [never] ? false : true;
export type Selected_ensures<T extends 1 | 2 | undefined> = [T] extends [1] ? true : false;

type Shares<K extends \"x\" | \"y\"> =
    [Partial<Record<K, 1>>] extends [{ x?: number; other?: 2 }] ? true : false;
export type Shares_ensures<K extends \"x\" | \"y\"> =
    [K] extends [never] ? true : [\"x\"] extends [K] ? true : false;
"

private def optionalConditionsFaultTS := letters "type Left = { x?: 1 };
type Right = { y?: 2 };
type Probe<T extends Left> = T extends Right ? true : false;
type Tagged = { id: 1; note?: string };
type Choice = { id: 1 } | { id: 2 };

export type check_disjoint = [Probe<Left>, true];
export type check_bridge = [Probe<{}>, false];
export type check_extract = [Extract<Choice, Tagged>[\"id\"], 2];
export type check_exclude = [Exclude<Choice, Tagged>[\"id\"], 2];
export type check_keys = [keyof Exclude<Left | {}, Right>, never];

type Each<T> = T extends Tagged ? \"yes\" : \"no\";
type Single<T> = Each<{ id: T }>;
export type Single_ensures<T extends 1 | 2> = T extends 1 ? \"yes\" : \"no\";
"

example : ProgramCorrect optionalConditionsTS := decide_iff.mp (by decide +kernel)
example : (read optionalConditionsTS).map File.counts =
    some [1,1,1,1,1,1,1,1,1,1,1,1,1,8,4] := by decide +kernel

private def condDisjoint : Witness :=
  ⟨letters "check_disjoint",[],letters "false",letters "true",false,letters "false"⟩
private def condBridge : Witness :=
  ⟨letters "check_bridge",[],letters "true",letters "false",false,letters "true"⟩
private def condExtract : Witness :=
  ⟨letters "check_extract",[],letters "1",letters "2",false,letters "1"⟩
private def condKeys : Witness :=
  ⟨letters "check_keys",[],letters "\"x\"",letters "never",false,letters "\"x\""⟩
private def condNever : Witness :=
  ⟨letters "Single",[letters "never"],letters "\"yes\"",letters "never",false,letters "\"yes\""⟩

private theorem conditionalVerdicts : (read optionalConditionsFaultTS).map File.verdicts =
    some [some condDisjoint,some condBridge,some condExtract,none,
      some condKeys,some condNever] := by decide +kernel

example : ∃ f, Corresponds optionalConditionsFaultTS f ∧
    CounterexampleAt optionalConditionsFaultTS f 0 condDisjoint ∧
    CounterexampleAt optionalConditionsFaultTS f 1 condBridge ∧
    CounterexampleAt optionalConditionsFaultTS f 2 condExtract ∧
    CorrectAt optionalConditionsFaultTS f 3 ∧
    CounterexampleAt optionalConditionsFaultTS f 4 condKeys ∧
    CounterexampleAt optionalConditionsFaultTS f 5 condNever ∧
    ¬ProgramCorrect optionalConditionsFaultTS := by
  obtain ⟨f,parsed,observed⟩ := Option.map_eq_some_iff.mp conditionalVerdicts
  have h := read_iff.mp parsed
  refine ⟨f,h,h.exposesAt ?_,h.exposesAt ?_,h.exposesAt ?_,h.correctAt ?_,h.exposesAt ?_,
    h.exposesAt ?_,h.refutedProgram (w := condDisjoint) (i := 0) ?_⟩ <;> rw [observed] <;> rfl

-- Extract<{}, {x?:1}> is {}. Its downward closure admits {y?:2},
-- even though that constituent fails the direct test against {x?:1}.
example : ∃ src dst out q, Utility.select true src dst = some out ∧
    Admits out q ∧ ¬Direct.Assigns [q] dst := by
  refine ⟨[.record []],[.record [⟨textUnits "x",false,true,[.num 1]⟩]],[.record []],
    .record [⟨textUnits "y",false,true,[.num 2]⟩],rfl,
    ⟨_,List.mem_singleton_self _,rfl⟩,?_⟩
  rw [← Direct.assignable_iff]
  decide +kernel

-- Suppressing distribution or using a union of targets can require
-- object comparisons outside the singleton rule.
example : rejects "type check_all =
    [[{id: 1} | {id: 2}] extends [{id: number; tag?: false}] ? 1 : 0, 1];" =
    true := by decide +kernel
example : rejects "type check_some = [Extract<{}, {x?: 1} | {y?: 2}>, {}];" =
    true := by decide +kernel
example : rejects "type check_builtin =
    [Exclude<{x: 1}, {x: 1; valueOf?: unknown}>, never];" = true := by decide +kernel

-- A direct comparison never inserts a missing key or enables indexing
-- that property. Every helper bound is checked at each concrete call.
example : rejects "type Read<T> = T extends {id: 1; tag?: string} ? T['tag'] : never;
type check_access = [Read<{id: 1}>, unknown];" = true := by decide +kernel
example : rejects "type Read<T extends {id: 1; tag?: string}> = T['tag'];
type check_access = [Read<{id: 1}>, unknown];" = true := by decide +kernel
example : rejects "type R<T extends {y?: 2}> = T;
type Bridge<T extends {}> = R<T>;
type check_bridge = [keyof Bridge<{x?: 1}>, 'x'];" = true := by decide +kernel

private def mappedTS := letters "type Settings = {
    readonly id: 1;
    nickname?: \"x\" | undefined;
    explicit: boolean | undefined;
};
type Copy<T> = { [P in keyof T]: T[P] };
type Freeze<T> = { +readonly [P in keyof T]: T[P] };
type Input<T> = { -readonly [P in keyof T]+?: T[P] };
type Complete<T> = { [P in keyof T]-?: T[P] };
type Choice = { kind: \"left\"; left: 1 } | { kind: \"right\"; right: 2 };
type Common = { [P in keyof Choice]: Choice[P] };
type AllKeys<T> = T extends unknown ? keyof T : never;

export type check_preserve = [Copy<Settings>, Settings];
export type check_readonly = [Freeze<Settings>, Settings];
export type check_optional = [Input<Settings>[\"id\"], 1 | undefined];
export type check_required = [Complete<Settings>[\"nickname\"], \"x\"];
export type check_explicit = [Complete<Settings>[\"explicit\"], boolean | undefined];
export type check_roundtrip = [Complete<Input<Settings>>[\"explicit\"], boolean];
export type check_distribute = [AllKeys<Copy<Choice>>, \"kind\" | \"left\" | \"right\"];
export type check_concrete = [Common, { kind: \"left\" | \"right\" }];
export type check_empty = [Copy<never>, never];
export type check_literals = [{ [K in \"x\" | \"y\"]: K }, { x: \"x\"; y: \"y\" }];

type Flags<K extends \"a\" | \"b\"> = { [P in \"a\" | \"b\"]: P extends K ? true : false };
export type Flags_ensures<K> = {
    a: [\"a\"] extends [K] ? true : false;
    b: [\"b\"] extends [K] ? true : false;
};
"

private def mappedFaultTS := letters "type Input<T> = { [P in keyof T]?: T[P] };
type Copy<T> = { [P in keyof T]: T[P] };
type Choice = { kind: \"left\"; left: 1 } | { kind: \"right\"; right: 2 };
type Common = { [P in keyof Choice]: Choice[P] };
type AllKeys<T> = T extends unknown ? keyof T : never;

export type check_optional = [Input<{ id: 1 }>, { id: 1 | undefined }];
export type check_required = [{ id: 1 }, { readonly id: 1 }];
export type check_union = [AllKeys<Copy<Choice>>, AllKeys<Common>];

type Flag<K extends \"a\" | \"b\"> = { [P in \"a\" | \"b\"]: P extends K ? true : false };
export type Flag_ensures<K> = { a: [\"a\"] extends [K] ? true : false; b: false };
"

example : ProgramCorrect mappedTS := decide_iff.mp (by decide +kernel)
example : (read mappedTS).map File.counts =
    some [1,1,1,1,1,1,1,1,1,1,4] := by decide +kernel

private def mayBeAbsent : Witness :=
  ⟨letters "check_optional",[],letters "{ \"id\"?: 1 }",letters "{ \"id\": 1 | undefined }",
    false,letters "{ \"id\"?: 1 }"⟩
private def extraKeys : Witness :=
  ⟨letters "check_union",[],letters "\"kind\" | \"left\" | \"right\"",letters "\"kind\"",
    false,letters "\"left\""⟩
private def wrongFlag : Witness :=
  ⟨letters "Flag",[letters "\"b\""],letters "{ \"a\": false; \"b\": true }",
    letters "{ \"a\": false; \"b\": false }",false,letters "{ \"a\": false; \"b\": true }"⟩
example : (read mappedFaultTS).map File.verdicts =
    some [some mayBeAbsent,none,some extraKeys,some wrongFlag] := by decide +kernel

example : ProgramCorrect (letters "type P = 'prior';
type Names<T> = { [P in keyof T]: P };
type check_shadow = [Names<{ now: false }>, { now: 'now' }];") :=
  decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "type A = { readonly id?: 1; req: 1 | undefined };
type check_fixed = [{ -readonly [P in keyof A]-?: A[P] }, { id: 1; req: 1 | undefined }];") :=
  decide_iff.mp (by decide +kernel)
example : rejects "type Identity<T> = T;
type Copy<T> = { [P in keyof Identity<T>]: T[P] };
type check_bad = [Copy<{ id: 1 }>, { id: 1 }];" = true := by decide +kernel
example : rejects "type Keys<T> = keyof T;
type Copy<T> = { [P in Keys<T>]: T[P] };
type check_bad = [Copy<{ id: 1 }>, { id: 1 }];" = true := by decide +kernel
example : rejects "type A = { readonly id: 1 } | { id: 2 };
type check_alias = [{[P in keyof A]: A[P]}, {id: 1|2}];" = true := by decide +kernel
example : rejects "type A = { id?: 1 } | { id: 2 };
type check_alias = [{[P in keyof A]: A[P]}, {id?: 1|2}];" = true := by decide +kernel
example : ProgramCorrect (letters "type Copy<T> = { [P in keyof T]: T[P] };
type check_scalar = [Copy<string>, string];
type check_tuple = [Copy<[1]>, [1]];") := decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "type A = { a: 1 } | { b: 2 };
type check_empty = [{ [P in keyof A]: P }, {}];") := decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "type check_remap = [{ [P in 'x' as 'y']: P }, {y: 'x'}];") :=
  decide_iff.mp (by decide +kernel)

-- A missing built-in member is not evidence for a false conditional.
example : rejects "type check_proto = [{ id: 1 } extends { toString: unknown } ? true : false, false];" =
    true := by decide +kernel
example : rejects "type Builtins = {[P in 'constructor' | 'valueOf']: unknown};
type check_generated = [{id:1} extends Builtins ? 1 : 2, 2];" = true := by decide +kernel
example : rejects "type check_escaped = [{id:1}, {'to\\u0053tring': unknown}];" =
    true := by decide +kernel
example : ProgramCorrect (letters "type check_explicit = [{toString: 'own'}, {toString:'own'}];") :=
  decide_iff.mp (by decide +kernel)

private def objectInferenceTS := letters "type Read<T> = T extends { readonly value: infer V } ? V : \"missing\";
type Entire<T> = [T] extends [{ value: infer V }] ? V : \"missing\";
type Collect<T> = [T] extends [{ left: infer X; right: infer X }] ? X : never;
type Pairs<T> = T extends { left: infer L; right: infer R } ? [L, R] : never;
type Locked<T> = [T] extends [{ left: infer L; right: infer R }] ? [L, R] : never;
type Tagged<T> = T extends { kind: \"ok\"; value: infer V } ? V : never;
type Shadow<T> = T extends { value: infer T } ? T : T;

type Rows = { left: 1; right: \"x\" } | { left: 2; right: \"y\" };
type Mixed = { readonly value: \"a\" } | { value: \"b\" } | { other: false };

export type check_each = [Read<Mixed>, \"a\" | \"b\" | \"missing\"];
export type check_entire = [Entire<Mixed>, \"missing\"];
export type check_optional = [Read<{ value?: 1 }>, \"missing\"];
export type check_undefined = [Entire<{ value: 1 | undefined }>, 1 | undefined];
export type check_collect = [Collect<Rows>, 1 | 2 | \"x\" | \"y\"];
export type check_pair = [Pairs<Rows>, [1, \"x\"] | [2, \"y\"]];
export type check_locked = [Locked<Rows>, [1 | 2, \"x\" | \"y\"]];
export type check_never = [Read<never>, never];
export type check_unknown = [Entire<never>, unknown];
export type check_empty = [Read<{ value: never }>, never];
export type check_nullish = [Read<null | undefined>, \"missing\"];
export type check_tagged = [Tagged<{ kind: \"ok\"; value: 1 } | { kind: \"error\"; value: 2 }>, 1];
export type check_scope = [Shadow<{ value: 1 } | { fallback: 2 }>, 1 | { fallback: 2 }];

type Unbox<T extends \"a\" | 2 | false | undefined> = Read<{ value: T }>;
export type Unbox_ensures<T> = T;
"

private def objectInferenceFaultTS := letters "type Read<T> = T extends { value: infer V } ? V : \"missing\";
type Entire<T> = [T] extends [{ value: infer V }] ? V : \"missing\";
type Collect<T> = T extends { left: infer V; right: infer V } ? V : never;

export type check_locked = [Entire<{ value: 1 } | { other: 2 }>, 1];
export type check_optional = [Read<{ value?: 1 }>, \"missing\"];
export type check_repeat = [Collect<{ left: 1; right: 2 }>, 1];

type Unbox<T extends \"x\" | \"y\"> = Read<{ value: T }>;
export type Unbox_ensures<T> = T extends \"x\" ? T : never;
"

example : ProgramCorrect objectInferenceTS := decide_iff.mp (by decide +kernel)
example : (read objectInferenceTS).map File.counts =
    some [1,1,1,1,1,1,1,1,1,1,1,1,1,16] := by decide +kernel

private def failedObject : Witness :=
  ⟨letters "check_locked",[],letters "\"missing\"",letters "1",false,letters "\"missing\""⟩
private def repeatedObject : Witness :=
  ⟨letters "check_repeat",[],letters "1 | 2",letters "1",false,letters "2"⟩
private def wrongObject : Witness :=
  ⟨letters "Unbox",[letters "\"y\""],letters "\"y\"",letters "never",false,letters "\"y\""⟩
example : (read objectInferenceFaultTS).map File.verdicts =
    some [some failedObject,none,some repeatedObject,some wrongObject] := by decide +kernel

example : ProgramCorrect (letters "type Payload<T> = T extends { readonly tag: 0 | 1; 'data': infer V } ? V : never;
type check_gate = [Payload<{tag: 0; data: 1} | {tag: 2; data: 3}>, 1];") :=
  decide_iff.mp (by decide +kernel)
example : rejects "type check_absent = [{ x: 2 } extends { value?: infer U } ? U : 0, 0];" =
    true := by decide +kernel
example : rejects "type check_length = [string extends { length: infer L } ? L : never, number];" =
    true := by decide +kernel
example : rejects "type check_inherit = [{id:1} extends {valueOf:infer V} ? true : false, false];" =
    true := by decide +kernel
example : rejects "type check_dup = [{id:1} extends {id:infer U; id:infer V} ? U : never, 1];" =
    true := by decide +kernel
example : rejects "type check_nested = [{id:1} extends {id:{key:infer V}} ? V : 0, 0];" =
    true := by decide +kernel

private def remapTS := letters "type Details = { readonly id: 1; name: \"Alice\"; token?: false };
type Public<T> = { [K in keyof T as K extends \"token\" ? never : K]: T[K] };
type Prefix<T> = { [K in keyof T as `api_${K & string}`]: T[K] };
type Clear<T> = { [K in keyof T as never]: T[K] };
type Keys<T> = T extends unknown ? keyof T : never;
type Choice = { a: 1 } | { b: 2 };

export type check_public = [Public<Details>, { readonly id: 1; name: \"Alice\" }];
export type check_prefix = [Prefix<Details>[\"api_token\"], false | undefined];
export type check_keys = [Keys<Prefix<Choice>>, \"api_a\" | \"api_b\"];
export type check_empty = [Clear<Details>, {}];
export type check_never = [Prefix<never>, never];
export type check_zero = [{ [K in never]: 1 }, {}];

type Numbers = { a: 1; b: 2 };
type Group<T> = { [K in keyof T as \"all\"]: T[K] };
type OneOrMore = { [K in keyof Numbers as K | \"all\"]: Numbers[K] };
type Together = { [K in keyof Numbers as \"all\"]: [K] extends [\"a\"] ? true : false };
type Separate = { [K in keyof Numbers as \"all\"]: K extends \"a\" ? true : false };
export type check_union = [Group<Numbers>, { all: 1 | 2 }];
export type check_reused = [OneOrMore, { a: 1; b: 2; all: 1 | 2 }];
export type check_together = [Together[\"all\"], false];
export type check_separate = [Separate[\"all\"], boolean];

type Mask<K extends \"a\" | \"b\"> = { [P in \"a\" | \"b\" as P extends K ? P : never]: P };
export type Mask_ensures<K> =
    [K] extends [never] ? {} :
    [K] extends [\"a\"] ? { a: \"a\" } :
    [K] extends [\"b\"] ? { b: \"b\" } :
    { a: \"a\"; b: \"b\" };
"

private def remapFaultTS := letters "type Group<T> = { [K in keyof T as \"all\"]: [K] extends [\"a\"] ? true : false };
type Source = { a: 1; b: 2 };
export type check_collision = [Group<Source>[\"all\"], boolean];
export type check_zero = [keyof { [K in keyof Source as never]: K }, never];
export type check_filtered = [keyof { [K in keyof Source as K extends \"b\" ? never : K]: K }, \"a\" | \"b\"];

type Show<K extends \"a\" | \"b\"> = keyof { [P in \"a\" | \"b\" as P extends K ? P : never]: P };
export type Show_ensures<K> = K extends \"a\" ? K : never;
"

example : ProgramCorrect remapTS := decide_iff.mp (by decide +kernel)
example : (read remapTS).map File.counts =
    some [1,1,1,1,1,1,1,1,1,1,4] := by decide +kernel

private def collision : Witness :=
  ⟨letters "check_collision",[],letters "false",letters "false | true",true,letters "true"⟩
private def filtered : Witness :=
  ⟨letters "check_filtered",[],letters "\"a\"",letters "\"a\" | \"b\"",true,letters "\"b\""⟩
private def wrongMask : Witness :=
  ⟨letters "Show",[letters "\"b\""],letters "\"b\"",letters "never",false,letters "\"b\""⟩
example : (read remapFaultTS).map File.verdicts =
    some [some collision,none,some filtered,some wrongMask] := by decide +kernel

example : rejects "type A = { readonly x: 1; y: 2 };
type check_mix = [{[P in keyof A as 'all']: A[P]}, {all: 1 | 2}];" = true := by decide +kernel
example : rejects "type A = { x?: 1; y: 2 };
type check_mix = [{[P in keyof A as 'all']: A[P]}, {all?: 1 | 2}];" = true := by decide +kernel
example : rejects "type check_mixed = [{ [P in 'a' as 1]: P }, never];" = true := by decide +kernel
example : rejects "type check_open = [{ [P in 'a' as string]: P }, never];" = true := by decide +kernel
example : rejects "type check_top = [{ [P in keyof never]: P }, {}];" = true := by decide +kernel
example : rejects "type check_builtin = [1, {}];" = true := by decide +kernel
example : ProgramCorrect (letters "type A = { readonly x?: 1; readonly y?: 2 };
type check_merged = [{-readonly [P in keyof A as 'all']-?: A[P]}, {all: 1 | 2}];") :=
  decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "type A = {a: 1; b: 2};
type check_alias = [{ [P in keyof A as 'x' | 'y' | P]: P }, {a:'a'; b:'b'; x:'a'|'b'; y:'a'|'b'}];") :=
  decide_iff.mp (by decide +kernel)

private def utilitiesTS := letters "type Profile = { readonly id: 1; tag?: \"ok\" | undefined; active: boolean | undefined };
type Choice = { kind: \"x\"; x: 1 } | { kind: \"y\"; y: 2 };
type EachKey<T> = T extends unknown ? keyof T : never;
type IsX<T> = T extends { kind: \"x\" } ? true : false;

export type check_optional = [Partial<Profile>[\"id\"], 1 | undefined];
export type check_restore = [Required<Profile>[\"tag\"], \"ok\"];
export type check_explicit = [Required<Profile>[\"active\"], boolean | undefined];
export type check_single = [IsX<Pick<Choice, \"kind\">>, false];
export type check_common = [keyof Omit<Choice, \"absent\">, \"kind\"];
export type check_distribute = [EachKey<Readonly<Choice>>, \"kind\" | \"x\" | \"y\"];
export type check_extract = [Extract<Choice, { kind: \"x\" }>, { kind: \"x\"; x: 1 }];
export type check_record = [Record<\"a\" | \"b\", 1 | 2>, { a: 1 | 2; b: 1 | 2 }];
export type check_empty = [Record<never, unknown>, {}];
export type check_unknown = [NonNullable<unknown>, {}];
export type check_nullish = [NonNullable<null | undefined>, never];

type Select<K extends keyof Profile> = Pick<Profile, K>;
export type Select_ensures<K extends keyof Profile> = Omit<Profile, Exclude<keyof Profile, K>>;

type Present<T> = NonNullable<T>;
export type Present_ensures<T extends \"a\" | 2 | false | null | undefined> =
    Exclude<T, null | undefined>;
"

private def utilitiesFaultTS := letters "type Choice = { kind: \"x\"; x: 1 } | { kind: \"y\"; y: 2 };
type IsX<T> = T extends { kind: \"x\" } ? true : false;

export type check_union = [IsX<Pick<Choice, \"kind\">>, boolean];
export type check_restored = [Required<Partial<{ id: 1 | undefined }>>[\"id\"], 1 | undefined];
export type check_absent = [NonNullable<null | undefined>, never];
export type check_broad = [Exclude<string, \"x\">, never];

type Present<T> = NonNullable<T>;
export type Present_ensures<T extends \"a\" | null | undefined> = Exclude<T, null>;
"

private def utilitiesShadowTS := letters "type Pick<T, K> = K;
type Exclude<T, U> = U;
type Local<Required> = Required;
type Input = { id: 1; other: 2 };

export type check_pick = [Pick<Input, \"id\">, \"id\"];
export type check_exclude = [Exclude<1 | 2, 2>, 2];
export type check_bound = [Local<false>, false];
export type check_library = [Omit<Input, \"other\">, { id: 1 }];
"

example : ProgramCorrect utilitiesTS := decide_iff.mp (by decide +kernel)
example : (read utilitiesTS).map File.counts =
    some [1,1,1,1,1,1,1,1,1,1,1,8,32] := by decide +kernel
example : ProgramCorrect utilitiesShadowTS := decide_iff.mp (by decide +kernel)

private def notDistributed : Witness :=
  ⟨letters "check_union",[],letters "false",letters "false | true",true,letters "true"⟩
private def notRestored : Witness :=
  ⟨letters "check_restored",[],letters "1",letters "1 | undefined",true,letters "undefined"⟩
private def notEliminated : Witness :=
  ⟨letters "check_broad",[],letters "string",letters "never",false,letters "string"⟩
private def stillUndefined : Witness :=
  ⟨letters "Present",[letters "undefined"],letters "never",letters "undefined",true,letters "undefined"⟩
example : (read utilitiesFaultTS).map File.verdicts =
    some [some notDistributed,some notRestored,none,some notEliminated,some stillUndefined] :=
  by decide +kernel

example : rejects "type check_forward = [Partial<{id:1}>, 2]; type Partial<T> = 2;" = true :=
  by decide +kernel
example : rejects "type Partial_ensures<T extends never> = never;" = true := by decide +kernel
example : rejects "type check_wide = [Record<string, 1>, {id: 1}];" = true := by decide +kernel
example : ProgramCorrect (letters "type check_array = [Readonly<number[]>, readonly number[]];") :=
  decide_iff.mp (by decide +kernel)
example : rejects "type check_tuple = [Partial<[1,2]>, {}];" = true := by decide +kernel
example : rejects "type check_unknown = [1, NonNullable<unknown>];" = true := by decide +kernel
example : rejects "type check_top = [Pick<never, 'x'>, {x:never}];" = true := by decide +kernel
example : rejects "type check_projection = [Pick<{id: 1}|{id?: 2}, 'id'>, {id?: 1|2}];" = true :=
  by decide +kernel
example : rejects "type check_filter = [Omit<{id: 1}|{readonly id: 2}, never>, {id: 1|2}];" = true :=
  by decide +kernel

-- Optionality can be removed before instantiation. If T is later
-- instantiated by undefined, these projections can still be undefined.
example : rejects "type Req<T> = { [P in keyof T]-?: T[P] };
type G<T> = Req<{ x?: T }>[\"x\"];
export type check_order = [G<undefined>, never];" = true := by decide +kernel
example : rejects "type G<T> = Required<{ x?: T }>[\"x\"];
export type check_order = [G<undefined>, never];" = true := by decide +kernel
example : rejects "type A<U> = { x?: U };
type R<X> = { +readonly [P in keyof X] - /*x*/ ? : X[P]; };
type G<T> = R<A<T>>['x'];
type check_order = [G<1 | undefined>, 1];" = true := by decide +kernel
example : rejects "type A = {x?: 1}; type G<T> = { [P in keyof A]-?: T };
type B<T> = G<T>['x']; type check_order = [B<undefined>, never];" = true := by decide +kernel
example : rejects "type G<T> = Required<Partial<{x: T}>>['x'];
type check_order = [G<1 | undefined>, 1];" = true := by decide +kernel
example : rejects "type check_order = [undefined extends infer U ?
    Required<{ x?: U }>['x'] : 0, never];" = true := by decide +kernel
example : rejects "type A = {x?: 1};
type check_order = [undefined extends infer U ? { [P in keyof A]-?: U }['x'] : 0, never];" =
    true := by decide +kernel

-- Fully instantiated arguments may still be indexed by a bound key.
example : ProgramCorrect (letters "type R<T> = { [P in keyof T]-?: T[P] };
type A<T> = { x?: T }; type B = { x?: 1 | undefined; y: 2 | undefined };
type check_direct = [Required<A<undefined>>['x'], never];
type check_alias = [R<A<1 | undefined>>['x'], 1];
type check_read<K extends 'x' | 'y'> = [Required<B>[K], R<B>[K]];") :=
  decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "type Required<T> = T;
type A<T> = Required<{ x?: T }>['x']; type check_shadow = [A<undefined>, undefined];") :=
  decide_iff.mp (by decide +kernel)

private def sequenceUtilitiesTS := letters "type Mutable<T> = { -readonly [P in keyof T]: T[P] };
type Copy<T> = { [P in keyof T]: T[P] };
type Strip<T> = { [P in keyof T]-?: T[P] };
type ElementOf<T> = T extends ReadonlyArray<infer V> ? V : never;
type Choice = [1, false] | string[] | { id: 3 } | null;

export type check_frozen = [Readonly<number[]>, readonly number[]];
export type check_array = [Required<ReadonlyArray<1 | undefined>>, readonly 1[]];
export type check_tuple = [Required<readonly [1 | undefined]>, readonly [1 | undefined]];
export type check_partial = [Partial<readonly 2[]>, readonly (2 | undefined)[]];
export type check_never = [Partial<never[]>, undefined[]];
export type check_empty = [Partial<readonly []>, readonly []];
export type check_scalar = [Copy<\"hello\" | null | undefined>, \"hello\" | null | undefined];
export type check_top = [Readonly<unknown>, {}];
export type check_unknown = [Required<Partial<ReadonlyArray<unknown>>>, readonly unknown[]];
export type check_union = [Mutable<Readonly<Choice>>, Choice];
export type check_flip = [Mutable<readonly [false, 2]>, [false, 2]];
export type check_strip = [Strip<readonly (null | undefined)[]>, readonly null[]];

type Values<T> = ElementOf<Partial<ReadonlyArray<T>>>;
export type Values_ensures<T extends 1 | \"a\" | null | undefined> = T | undefined;
"

private def sequenceUtilitiesFaultTS := letters "type ElementOf<T> = T extends readonly (infer V)[] ? V : never;

export type check_frozen = [Readonly<1[]>, 1[]];
export type check_required = [ElementOf<Required<(1 | undefined)[]>>, 1 | undefined];
export type check_tuple = [ElementOf<Required<[1 | undefined]>>, 1];
export type check_never = [ElementOf<Required<undefined[]>>, never];

type Values<T> = ElementOf<Partial<ReadonlyArray<T>>>;
export type Values_ensures<T extends \"a\" | undefined> = T;
"

private def sequenceUtilitiesShadowTS := letters "type Readonly<T> = T;
type Partial<T> = \"custom\";
type Required<T> = T;
type Input<T> = Required<ReadonlyArray<T>>;
type Local<Readonly> = Readonly;

export type check_array = [Readonly<number[]>, number[]];
export type check_tuple = [Partial<[1, 2]>, \"custom\"];
export type check_required = [Input<undefined>, readonly undefined[]];
export type check_param = [Local<false>, false];
"

example : ProgramCorrect sequenceUtilitiesTS := decide_iff.mp (by decide +kernel)
example : (read sequenceUtilitiesTS).map File.counts =
    some [1,1,1,1,1,1,1,1,1,1,1,1,16] := by decide +kernel
example : ProgramCorrect sequenceUtilitiesShadowTS := decide_iff.mp (by decide +kernel)

private def frozenArray : Witness :=
  ⟨letters "check_frozen",[],letters "readonly 1[]",letters "1[]",false,letters "readonly 1[]"⟩
private def requiredIndex : Witness :=
  ⟨letters "check_required",[],letters "1",letters "1 | undefined",true,letters "undefined"⟩
private def requiredPosition : Witness :=
  ⟨letters "check_tuple",[],letters "1 | undefined",letters "1",false,letters "undefined"⟩
private def addedUndefined : Witness :=
  ⟨letters "Values",[letters "never"],letters "undefined",letters "never",false,letters "undefined"⟩
example : (read sequenceUtilitiesFaultTS).map File.verdicts =
    some [some frozenArray,some requiredIndex,some requiredPosition,none,some addedUndefined] :=
  by decide +kernel

example : rejects "type check_t = [Partial<readonly [1] | number[]>, readonly [1] | (number | undefined)[]];" = true :=
  by decide +kernel
example : rejects "type Widen<T> = { [P in keyof T]: T[P] | undefined };
type check_widen = [Widen<number[]>, (number | undefined)[]];" = true := by decide +kernel
example : rejects "type Labels<T> = { [P in keyof T]: P };
type check_ix = [Labels<[1]>, ['0']];" = true := by decide +kernel
example : rejects "type M<T> = { -readonly [P in keyof T as P]: T[P] };
type check_remap = [M<readonly number[]>, number[]];" = true := by decide +kernel
example : rejects "type M<T> = { -readonly [P in keyof T as P]: T[P] };
type check_remap = [M<readonly [1]>, [1]];" = true := by decide +kernel
example : rejects "type ReadonlyArray<T> = T; type check_shadow = [ReadonlyArray<1>, 1];" = true :=
  by decide +kernel

-- Instantiation order still matters for arrays, even inside helpers.
example : rejects "type G<T> = Required<Partial<T[]>>;
type check_order = [G<undefined>, never[]];" = true := by decide +kernel
example : rejects "type R<T> = { [P in keyof T]-?: T[P] };
type G<T> = R<ReadonlyArray<T>>; type check_order = [G<1 | undefined>, readonly 1[]];" = true :=
  by decide +kernel
example : rejects "type E<T> = T extends ReadonlyArray<infer V> ? V : never;
type G<T> = E<Required<T[]>>; type check_order = [G<undefined>, never];" = true :=
  by decide +kernel

private def sequenceIndexTS := letters r#"type Row = readonly ["start", 42 | undefined, true];
type Other = [false, "end"];
type Values = readonly (bigint | undefined)[];

export type check_slot = [Row[1], 42 | undefined];
export type check_named = [Row["0" | "2"], "start" | true];
export type check_all = [Row[number], "start" | 42 | undefined | true];
export type check_length = [Row["length"], 3];
export type check_empty = [(readonly [])[number], never];
export type check_implicit = [Row[never], Row[number]];
export type check_text = ["ab"[never], string];
export type check_size = ["ab"["length"], number];
export type check_object = [{ x: 1 }[never], never];
export type check_bottom = [never[number], never];
export type check_array = [Values[120], bigint | undefined];
export type check_arrayKey = [Values["4294967295"], bigint | undefined];
export type check_arity = [Values["length"], number];
export type check_join = [(Row | Other)[0], "start" | false];
export type check_lengths = [(Row | Other)["length"], 2 | 3];
export type check_mixed = [(Values | Other)[1], bigint | undefined | "end"];
export type check_keys = [Other[1 | "length"], "end" | 2];

type At<K extends 0 | 1 | 2> = Row[K];
export type At_ensures<K extends 0 | 1 | 2> =
    [K] extends [never] ? Row[number] :
    K extends 0 ? "start" : K extends 1 ? 42 | undefined : true;
"#
private def sequenceIndexFaultTS := letters r#"type Row = readonly ["left", 2];

export type check_slot = [Row[0], "right"];
export type check_bounds = [Row["length"], number];
export type check_array = [bigint[][number], bigint | undefined];
export type check_never = [Row[never], never];
export type check_named = [Row["1"], 2];

type Column<K extends 0 | 1> = Row[K];
export type Column_ensures<K extends 0 | 1> =
    [K] extends [never] ? Row[number] : K extends 0 ? "left" : 1;
"#

example : ProgramCorrect sequenceIndexTS := decide_iff.mp (by decide +kernel)

example : (read sequenceIndexTS).map File.counts =
    some [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8] := by decide +kernel

example : (read sequenceIndexFaultTS).map File.verdicts =
    some [some ⟨letters "check_slot",[],letters "\"left\"",letters "\"right\"",false,letters "\"left\""⟩,
      some ⟨letters "check_bounds",[],letters "2",letters "number",true,letters "number"⟩,
      some ⟨letters "check_array",[],letters "bigint",letters "bigint | undefined",true,letters "undefined"⟩,
      some ⟨letters "check_never",[],letters "\"left\" | 2",letters "never",false,letters "\"left\""⟩,
      none,some ⟨letters "Column",[letters "1"],letters "2",letters "1",false,letters "2"⟩] := by
  decide +kernel

-- The same key can select an index signature or leave a record empty.
example : ProgramCorrect (letters "type check_indexed = [number[][never], number];
    type check_tuple = [[1,2][never], 1 | 2];
    type check_string = [string[never], string];
    type check_record = [{ id: 1 }[never], never];
    type check_bottom = [never[number], never];") := decide_iff.mp (by decide +kernel)

-- No implicit truncation, dropping a branch, or ignoring an unknown key.
example : (["type check_key = [[1,2]['01'], 2];",
    "type check_key = [[1,2]['-0'], 1];",
    "type check_key = [[1,2][0 | 2], 1];",
    "type check_key = [([1,2] | [1])[1], 2];",
    "type check_key = [number[][0 | 'push'], number];",
    "type check_key = [number[]['9007199254740992'], number];",
    "type check_key = [(string[] | { id: 1 })[never], never];",
    "type check_key = [number[][-1], number];"].all rejects) = true := by decide +kernel

-- A newline before an index or array suffix can end the type alias.
-- TypeScript then reads the bracket as a separate expression statement.
example : rejects "type A = [1,2]
[0]; export type check_bad = [A, 1];" = true := by decide +kernel
example : rejects "type A = string
[]; export type check_bad = [A, string[]];" = true := by decide +kernel
example : rejects "type A = Readonly<[1,2]>
[\"length\"]; export type check_bad = [A, 2];" = true := by decide +kernel
example : rejects "type A = Partial<ReadonlyArray<1>> /*marker
*/ [0]; export type check_bad = [A, 1 | undefined];" = true := by decide +kernel
example : rejects "type A = \"abc\" //break
[\"length\"]; export type check_bad = [A, number];" = true := by decide +kernel
example : rejects "type A = `abc`
[0]; export type check_bad = [A, string];" = true := by decide +kernel
example : rejects "type A = ([1,2])\r[0]; export type check_bad = [A, 1];" = true := by decide +kernel
example : rejects "type A = { x: 1 }\u2028[\"x\"]; export type check_bad = [A, 1];" = true := by decide +kernel
example : rejects "type A = 'abc' /*a*/ \u2029 /*b*/ [0]; export type check_bad = [A, string];" = true := by decide +kernel
example : rejects "type A = [1, 2]/*\r
*/ [\"length\"]; export type check_bad = [A, 2];" = true := by decide +kernel
example : rejects "type A = [1]/* X */
// Y
/* Z */ [0]; export type check_bad = [A, 1];" = true := by decide +kernel
example : rejects "type A = 1[]
[0]; export type check_bad = [A, 1];" = true := by decide +kernel

-- The bracket remains legal where a new tuple, member or branch starts.
-- Newlines after '[' or in literal text do not detach a postfix index.
example : ProgramCorrect (letters "type A =
 [1,2]; export type check_good = [A[0], 1];") :=
  decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "type A = readonly
 [1,2]; export type check_good = [A[1], 2];") :=
  decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "type A = Readonly<
 [1, 2]>; export type check_good = [A[\"length\"], 2];") :=
  decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "type A = [1,
 2][
0]; export type check_good = [A, 1];") :=
  decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "type A = [1,2] /*no line break*/ [0]; export type check_good = [A, 1];") :=
  decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "type A = string |
 [1,2]; export type check_good = [A[0], string | 1];") :=
  decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "type A<T> = T extends
 [infer V] ? V : never; export type check_good = [A<[1]>, 1];") :=
  decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "type A<T> = {
 [K in keyof T]: T[K] }; export type check_good = [A<[1]>[0], 1];") :=
  decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "type A = {
 x:
 1 }; export type check_good =
 [A[\"x\"], 1];") :=
  decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "type A<T> = T extends \"ok\" ?
 [1] :
 [2]; export type check_good = [A<\"ok\">[0], 1];") :=
  decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "type A = `a
[0]`['length']; export type check_good = [A, number];") :=
  decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "type A = `${
[1][0]}`; export type check_good = [A, '1'];") :=
  decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "type A = [1,2] // trailing comment
; type check_good = [A[0],1];") :=
  decide_iff.mp (by decide +kernel)
example : ProgramCorrect (letters "#!/usr/bin/env tsx
type A =
[1]; export type check_good = [A[0], 1];") :=
  decide_iff.mp (by decide +kernel)

private def functionUtilitiesTS := letters r#"type F = (id: 1, verbose: boolean) => "ok";

export type check_p = [Parameters<F>, [1, boolean]];
export type check_r = [ReturnType<F>, "ok"];
export type check_arity = [Parameters<F>["length"], 2];
export type check_second = [Parameters<F>[1], boolean];

type Empty = () => never;
export type check_empty = [Parameters<Empty>, []];
export type check_bottom = [ReturnType<Empty>, never];

type Key = "left" | "right";
type Load = (key: Key, retry: 0 | 1, tag: string | undefined) => { readonly key: Key; hit?: 1 };
type Args = Parameters<Load>;
export type Args_ensures = [Key, 0 | 1, string | undefined];
export type check_tag = [Args[2], string | undefined];
export type check_key = [ReturnType<Load>["key"], Key];
export type check_response = [ReturnType<Load>, { readonly key: Key; hit?: 1 }];

type PickArg<I extends 0 | 1 | 2> = Args[I];
export type PickArg_ensures<I extends 0 | 1 | 2> =
    [I] extends [never] ? Args[number] :
    I extends 0 ? Key : I extends 1 ? 0 | 1 : string | undefined;
"#

private def functionUtilitiesFaultTS := letters r#"type F = (id: 1, verbose: boolean) => "ok";

export type check_order = [Parameters<F>, [boolean, 1]];
export type check_readonly = [Parameters<F>, readonly [1, boolean]];
export type check_r = [ReturnType<F>, "ok" | "missing"];
export type check_count = [Parameters<F>["length"], 1];
export type check_second = [Parameters<F>[1], boolean];

type Result = ReturnType<F>;
export type Result_ensures = "missing";
"#

example : ProgramCorrect functionUtilitiesTS := decide_iff.mp (by decide +kernel)
example : (read functionUtilitiesTS).map File.counts =
    some [1,1,1,1,1,1,1,1,1,1,8] := by decide +kernel

private def wrongOrder : Witness :=
  ⟨letters "check_order",[],letters "[1, false | true]",letters "[false | true, 1]",
    false,letters "[1, false | true]"⟩
private def frozenParameters : Witness :=
  ⟨letters "check_readonly",[],letters "[1, false | true]",letters "readonly [1, false | true]",
    true,letters "readonly [1, false | true]"⟩
private def wideReturn : Witness :=
  ⟨letters "check_r",[],letters "\"ok\"",letters "\"ok\" | \"missing\"",true,letters "\"missing\""⟩
private def wrongArity : Witness :=
  ⟨letters "check_count",[],letters "2",letters "1",false,letters "2"⟩
private def wrongResult : Witness :=
  ⟨letters "Result",[],letters "\"ok\"",letters "\"missing\"",false,letters "\"ok\""⟩

private theorem functionVerdicts : (read functionUtilitiesFaultTS).map File.verdicts =
    some [some wrongOrder,some frozenParameters,some wideReturn,some wrongArity,none,
      some wrongResult] := by decide +kernel

example : ∃ f, Corresponds functionUtilitiesFaultTS f ∧
    CounterexampleAt functionUtilitiesFaultTS f 0 wrongOrder ∧
    CounterexampleAt functionUtilitiesFaultTS f 1 frozenParameters ∧
    CounterexampleAt functionUtilitiesFaultTS f 2 wideReturn ∧
    CounterexampleAt functionUtilitiesFaultTS f 3 wrongArity ∧
    CorrectAt functionUtilitiesFaultTS f 4 ∧
    CounterexampleAt functionUtilitiesFaultTS f 5 wrongResult ∧
    ¬ProgramCorrect functionUtilitiesFaultTS := by
  obtain ⟨f,parsed,observed⟩ := Option.map_eq_some_iff.mp functionVerdicts
  have h := read_iff.mp parsed
  refine ⟨f,h,h.exposesAt ?_,h.exposesAt ?_,h.exposesAt ?_,h.exposesAt ?_,h.correctAt ?_,
    h.exposesAt ?_,h.refutedProgram (w := wrongOrder) (i := 0) ?_⟩ <;> rw [observed] <;> rfl

-- Reject unsupported signatures and shadowed utility names throughout the module.
example : [
    "type F = (this: 1, x: 2) => 3; type check_signature = [Parameters<F>, [2]];",
    "type F = (x?: 1) => 2; type check_signature = [Parameters<F>, [x?: 1]];",
    "type F = (...args: [1, boolean]) => 2; type check_signature = [Parameters<F>, [1, boolean]];",
    "type F = { (x: 1): 2; (x: 2): 3 }; type check_signature = [ReturnType<F>, 3];",
    "type F = <T>(x: T) => T; type check_signature = [ReturnType<F>, unknown];",
    "type F<T> = (x: T) => T; type check_signature = [Parameters<F<1>>, [1]];",
    "type F = (x: 1) => 2; type G = F; type check_signature = [Parameters<G>, [1]];",
    "type check_signature = [Parameters<F>, [1]]; type F = (x: 1) => 2;",
    "type Parameters<T> = [2]; type F = (x: 1) => 2; type check_signature = [Parameters<F>, [2]];",
    "type F = (x: 1) => 2; type check_signature = [ReturnType<F>, 3]; type ReturnType<T> = 3;",
    "type F = (x: 1) => 2; type check_signature<F extends () => 3> = [ReturnType<F>, 3];",
    "type F = (x: never) => 1; type check_signature = [ReturnType<F>, 1];",
    "type Bottom = Exclude<1, 1>; type F = (x: 1, y: Bottom) => 2; type check_signature = [ReturnType<F>, 2];",
    "type F = (x: 1) => any; type check_signature = [ReturnType<F>, 1];",
    "type F = (x: [1]) => 2; type check_signature = [Parameters<F>, [[1]]];",
    "type A = (x: 1) => 2; type B = (x: 2) => 3; type F = A | B; type check_signature = [ReturnType<F>, 2 | 3];",
    "type F = (x: 1, x: 2) => 3; type check_f = [ReturnType<F>, 3];",
    "type F = () = > 1; type check_f = [ReturnType<F>, 1];",
    "type F = () =/*gap*/> 1; type check_f = [ReturnType<F>, 1];"].all rejects = true := by decide +kernel

private def stringMappingTS := letters r#"type Fields = { id: 1; readonly active: true; title?: "Hello" };
type Events<T> = { [K in keyof T as `on${Capitalize<K & string>}`]: T[K] };
type Fold<T> = { [K in keyof T as Lowercase<K & string>]: T[K] };

export type check_name = [Events<Fields>["onId"], 1];
export type check_optional = [Events<Fields>["onTitle"], "Hello" | undefined];
export type check_keys = [keyof Events<Fields>, "onId" | "onActive" | "onTitle"];
export type check_collision = [Fold<{ id: 1; ID: 2 }>["id"], 1 | 2];
export type check_upper = [Uppercase<"straße" | "café">, "STRASSE" | "CAFÉ"];
export type check_lower = [Lowercase<"İD">, "i\u0307d"];
export type check_suffix = [Capitalize<"ßeta">, "SSeta"];
export type check_head = [Uncapitalize<"URL">, "uRL"];
export type check_pair = [Uppercase<"a😀z">, "A😀Z"];
export type check_japanese = [Lowercase<"名前A">, "名前a"];
export type check_surrogate = [Capitalize<"\uD800x">, "\uD800x"];
export type check_empty = [Uncapitalize<"">, ""];
export type check_bottom = [Capitalize<never>, never];

type EventName<S extends "id" | "name" | "URL" | ""> = `on${Capitalize<S>}`;
export type EventName_ensures<S extends "id" | "name" | "URL" | ""> =
    S extends "id" ? "onId" : S extends "name" ? "onName" :
    S extends "URL" ? "onURL" : "on";
"#

private def stringMappingFaultTS := letters r#"export type check_first = [Capitalize<"userID">, "USERID"];
export type check_merge = [Uppercase<"a" | "A">, "A"];
export type check_expand = [Uppercase<"ß">, "ẞ"];
export type check_dot = [Lowercase<"İ">, "i"];
export type check_tail = [Uncapitalize<"ABC">, "abc"];

type Title<S extends "a" | "b"> = Capitalize<S>;
export type Title_ensures<S extends "a" | "b"> = S extends "a" ? "A" : "b";
"#

private def stringMappingShadowTS := letters r#"type Uppercase<S> = S;
type Lowercase<S> = 1;
type Capitalize<S> = [S, S];
type Uncapitalize<S> = 2;

export type check_upper = [Uppercase<"abc">, "abc"];
export type check_lower = [Lowercase<"ABC">, 1];
export type check_duo = [Capitalize<"x">, ["x", "x"]];
export type check_param<Uppercase extends "z"> = [Uppercase, Uppercase];
export type check_skip = [Uncapitalize<"ABC">, 2];
"#

example : ProgramCorrect stringMappingTS := decide_iff.mp (by decide +kernel)
example : ProgramCorrect stringMappingShadowTS := decide_iff.mp (by decide +kernel)

example : (read stringMappingTS).map File.counts =
    some [1,1,1,1,1,1,1,1,1,1,1,1,1,16] := by decide +kernel

example : (read stringMappingShadowTS).map File.counts = some [1,1,1,2,1] := by decide +kernel

example : (read stringMappingFaultTS).map File.verdicts =
    some [some ⟨letters "check_first",[],letters "\"UserID\"",letters "\"USERID\"",false,letters "\"UserID\""⟩,
      none,
      some ⟨letters "check_expand",[],letters "\"SS\"",letters "\"\\u1E9E\"",false,letters "\"SS\""⟩,
      some ⟨letters "check_dot",[],letters "\"i\\u0307\"",letters "\"i\"",false,letters "\"i\\u0307\""⟩,
      some ⟨letters "check_tail",[],letters "\"aBC\"",letters "\"abc\"",false,letters "\"aBC\""⟩,
      some ⟨letters "Title",[letters "\"b\""],letters "\"B\"",letters "\"b\"",false,letters "\"B\""⟩] :=
  by decide +kernel

-- A gap in a mapping table rejects the entire specification.
example : (["type check_bad = [Uppercase<string>,string];",
    "type check_bad = [Lowercase<'AΣ'>,'aς'];",
    "type check_bad = [Uppercase<'a'|'Δ'>, 'A'];",
    "type check_bad = [Capitalize<'𐐨xx'>, '𐐨xx'];",
    "type check_bad = [Uncapitalize<'𐐀xx'>, '𐐨xx'];",
    "type check_bad = [Capitalize<'a'>, 'a']; type Capitalize<T> = T;"].all rejects) = true :=
  by decide +kernel

-- No conversion of the suffix is needed, even when the suffix itself
-- contains a letter outside the modeled case table.
example : ProgramCorrect (letters "type check_suffix = [Capitalize<'aΣ𐐨'>, 'AΣ𐐨'];") :=
  decide_iff.mp (by decide +kernel)

end Tests

end Source.TypeLevel
