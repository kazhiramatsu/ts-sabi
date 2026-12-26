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

end Tests

end Source.TypeLevel
