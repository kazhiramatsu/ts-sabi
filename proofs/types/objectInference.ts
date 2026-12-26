type Read<T> = T extends { readonly value: infer V } ? V : "missing";
type Entire<T> = [T] extends [{ value: infer V }] ? V : "missing";
type Collect<T> = [T] extends [{ left: infer X; right: infer X }] ? X : never;
type Pairs<T> = T extends { left: infer L; right: infer R } ? [L, R] : never;
type Locked<T> = [T] extends [{ left: infer L; right: infer R }] ? [L, R] : never;
type Tagged<T> = T extends { kind: "ok"; value: infer V } ? V : never;
type Shadow<T> = T extends { value: infer T } ? T : T;

type Rows = { left: 1; right: "x" } | { left: 2; right: "y" };
type Mixed = { readonly value: "a" } | { value: "b" } | { other: false };

export type check_each = [Read<Mixed>, "a" | "b" | "missing"];
export type check_entire = [Entire<Mixed>, "missing"];
export type check_optional = [Read<{ value?: 1 }>, "missing"];
export type check_undefined = [Entire<{ value: 1 | undefined }>, 1 | undefined];
export type check_collect = [Collect<Rows>, 1 | 2 | "x" | "y"];
export type check_pair = [Pairs<Rows>, [1, "x"] | [2, "y"]];
export type check_locked = [Locked<Rows>, [1 | 2, "x" | "y"]];
export type check_never = [Read<never>, never];
export type check_unknown = [Entire<never>, unknown];
export type check_empty = [Read<{ value: never }>, never];
export type check_nullish = [Read<null | undefined>, "missing"];
export type check_tagged = [Tagged<{ kind: "ok"; value: 1 } | { kind: "error"; value: 2 }>, 1];
export type check_scope = [Shadow<{ value: 1 } | { fallback: 2 }>, 1 | { fallback: 2 }];

type Unbox<T extends "a" | 2 | false | undefined> = Read<{ value: T }>;
export type Unbox_ensures<T> = T;
