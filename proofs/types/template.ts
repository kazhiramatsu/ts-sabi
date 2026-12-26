type EventName<T extends string> = `on:${T}!`;
type Payload<T> = T extends `on:${infer K}!` ? K : never;
type Whole<T> = [T] extends [`on:${infer K}!`] ? K : "other";

export type check_product = [
    `${"item" | "tag"}-${1 | 2n}`,
    "item-1" | "item-2" | "tag-1" | "tag-2"
];
export type check_empty = [`empty:${never}`, never];
export type check_primitives = [`${boolean}:${null}:${undefined}`,
    "false:null:undefined" | "true:null:undefined"];
export type check_pattern = [Payload<"on:red!" | "on:!" | "other" | false>, "red" | ""];
export type check_locked = [Whole<"on:a!" | "other">, "other"];
export type check_no_candidate = [Whole<never>, string];
export type check_match = [Whole<EventName<"red" | "blue">>, "red" | "blue"];

type Roundtrip<T extends "id" | "name" | "📦" | ""> = Payload<EventName<T>>;
export type Roundtrip_ensures<T> = T;
