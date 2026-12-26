type ElementOf<T> = T extends ReadonlyArray<infer U> ? U : never;

export type check_elements = [ElementOf<readonly ["id", 5n]>, "id"];
export type check_fallback = [ElementOf<boolean>, never];

type Joined<T> = [T] extends [never] ? never : [T] extends ["x"] ? 1 : 2;
export type Joined_ensures<T extends "x" | "y"> = T extends "x" ? 1 : 2;

export type check_widening = ["narrow", string];
