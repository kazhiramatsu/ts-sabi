type Read<T> = T extends { value: infer V } ? V : "missing";
type Entire<T> = [T] extends [{ value: infer V }] ? V : "missing";
type Collect<T> = T extends { left: infer V; right: infer V } ? V : never;

export type check_locked = [Entire<{ value: 1 } | { other: 2 }>, 1];
export type check_optional = [Read<{ value?: 1 }>, "missing"];
export type check_repeat = [Collect<{ left: 1; right: 2 }>, 1];

type Unbox<T extends "x" | "y"> = Read<{ value: T }>;
export type Unbox_ensures<T> = T extends "x" ? T : never;
