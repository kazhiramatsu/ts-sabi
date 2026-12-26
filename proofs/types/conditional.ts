type ElementOf<T> = T extends readonly (infer U)[] ? U : never;
type Unwrap<T> = T extends ReadonlyArray<infer T> ? T : T;
type Whole<T> = [T] extends [ReadonlyArray<infer E>] ? E : "fallback";
type Each<T> = T extends string ? T[] : never;
type Together<T> = [T] extends [string] ? T[] : never;

export type check_elements = [
    ElementOf<readonly ["red", 3n] | readonly number[] | string>,
    number | "red" | 3n
];
export type check_shadow = [Unwrap<readonly 1[] | false>, 1 | false];
export type check_empty = [ElementOf<never>, never];
export type check_no_candidate = [Whole<never>, unknown];
export type check_whole = [Whole<readonly string[] | number>, "fallback"];
export type check_dist = [Each<"a" | "b">, "a"[] | "b"[]];
export type check_kept = [Together<"a" | "b">, ("a" | "b")[]];

type Keep<T> = T extends null | undefined ? never : T;
export type Keep_ensures<T extends "red" | 3 | false | null | undefined> =
    T extends string | number | boolean ? T : never;
