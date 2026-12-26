type Head<T> = T extends readonly [infer A, ...unknown[]] ? A : never;
type Tail<T> = T extends readonly [unknown, ...infer Rest] ? Rest : never;
type Mutable<T> = T extends [infer A, ...unknown[]] ? A : "blocked";

export type check_readonly = [Mutable<readonly [1]>, 1];
export type check_empty = [Tail<readonly [1]>, []];
export type check_mismatch = [Tail<readonly [1, 2, 3]>, readonly [2, 3]];

type Take<T extends "x" | "y"> = Head<readonly [T, true]>;
export type Take_ensures<T> = T extends "x" ? T : never;
