type Details = { readonly id: 1; name: "Alice"; token?: false };
type Public<T> = { [K in keyof T as K extends "token" ? never : K]: T[K] };
type Prefix<T> = { [K in keyof T as `api_${K & string}`]: T[K] };
type Clear<T> = { [K in keyof T as never]: T[K] };
type Keys<T> = T extends unknown ? keyof T : never;
type Choice = { a: 1 } | { b: 2 };

export type check_public = [Public<Details>, { readonly id: 1; name: "Alice" }];
export type check_prefix = [Prefix<Details>["api_token"], false | undefined];
export type check_keys = [Keys<Prefix<Choice>>, "api_a" | "api_b"];
export type check_empty = [Clear<Details>, {}];
export type check_never = [Prefix<never>, never];
export type check_zero = [{ [K in never]: 1 }, {}];

type Numbers = { a: 1; b: 2 };
type Group<T> = { [K in keyof T as "all"]: T[K] };
type OneOrMore = { [K in keyof Numbers as K | "all"]: Numbers[K] };
type Together = { [K in keyof Numbers as "all"]: [K] extends ["a"] ? true : false };
type Separate = { [K in keyof Numbers as "all"]: K extends "a" ? true : false };
export type check_union = [Group<Numbers>, { all: 1 | 2 }];
export type check_reused = [OneOrMore, { a: 1; b: 2; all: 1 | 2 }];
export type check_together = [Together["all"], false];
export type check_separate = [Separate["all"], boolean];

type Mask<K extends "a" | "b"> = { [P in "a" | "b" as P extends K ? P : never]: P };
export type Mask_ensures<K> =
    [K] extends [never] ? {} :
    [K] extends ["a"] ? { a: "a" } :
    [K] extends ["b"] ? { b: "b" } :
    { a: "a"; b: "b" };
