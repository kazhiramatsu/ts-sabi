type Settings = {
    readonly id: 1;
    nickname?: "x" | undefined;
    explicit: boolean | undefined;
};
type Copy<T> = { [P in keyof T]: T[P] };
type Freeze<T> = { +readonly [P in keyof T]: T[P] };
type Input<T> = { -readonly [P in keyof T]+?: T[P] };
type Complete<T> = { [P in keyof T]-?: T[P] };
type Choice = { kind: "left"; left: 1 } | { kind: "right"; right: 2 };
type Common = { [P in keyof Choice]: Choice[P] };
type AllKeys<T> = T extends unknown ? keyof T : never;

export type check_preserve = [Copy<Settings>, Settings];
export type check_readonly = [Freeze<Settings>, Settings];
export type check_optional = [Input<Settings>["id"], 1 | undefined];
export type check_required = [Complete<Settings>["nickname"], "x"];
export type check_explicit = [Complete<Settings>["explicit"], boolean | undefined];
export type check_roundtrip = [Complete<Input<Settings>>["explicit"], boolean];
export type check_distribute = [AllKeys<Copy<Choice>>, "kind" | "left" | "right"];
export type check_concrete = [Common, { kind: "left" | "right" }];
export type check_empty = [Copy<never>, never];
export type check_literals = [{ [K in "x" | "y"]: K }, { x: "x"; y: "y" }];

type Flags<K extends "a" | "b"> = { [P in "a" | "b"]: P extends K ? true : false };
export type Flags_ensures<K> = {
    a: ["a"] extends [K] ? true : false;
    b: ["b"] extends [K] ? true : false;
};
