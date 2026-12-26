type Group<T> = { [K in keyof T as "all"]: [K] extends ["a"] ? true : false };
type Source = { a: 1; b: 2 };
export type check_collision = [Group<Source>["all"], boolean];
export type check_zero = [keyof { [K in keyof Source as never]: K }, never];
export type check_filtered = [keyof { [K in keyof Source as K extends "b" ? never : K]: K }, "a" | "b"];

type Show<K extends "a" | "b"> = keyof { [P in "a" | "b" as P extends K ? P : never]: P };
export type Show_ensures<K> = K extends "a" ? K : never;
