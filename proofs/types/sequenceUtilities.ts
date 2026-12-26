type Mutable<T> = { -readonly [P in keyof T]: T[P] };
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
export type check_scalar = [Copy<"hello" | null | undefined>, "hello" | null | undefined];
export type check_top = [Readonly<unknown>, {}];
export type check_unknown = [Required<Partial<ReadonlyArray<unknown>>>, readonly unknown[]];
export type check_union = [Mutable<Readonly<Choice>>, Choice];
export type check_flip = [Mutable<readonly [false, 2]>, [false, 2]];
export type check_strip = [Strip<readonly (null | undefined)[]>, readonly null[]];

type Values<T> = ElementOf<Partial<ReadonlyArray<T>>>;
export type Values_ensures<T extends 1 | "a" | null | undefined> = T | undefined;
