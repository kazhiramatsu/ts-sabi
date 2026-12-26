type Profile = {
    readonly id: bigint;
    name: string;
    active: boolean;
    "data-key": 0 | 1;
};

type EventInfo = { kind: "ok"; value: 2; privateField: string } | { kind: "error"; value: -1 };
type Old = { then: false };
type Keys<Old> = keyof Old;
type Values<T> = T[keyof T];
type ValueIfPresent<T> = T extends { value: unknown } ? T["value"] : never;

export type check_keys = [keyof Profile, "name" | "data-key" | "active" | "id"];
export type check_known = [Profile["active" | "data-key"], boolean | 0 | 1];
export type check_common = [keyof EventInfo, "kind" | "value"];
export type check_values = [Values<EventInfo>, 2 | -1 | "error" | "ok"];
export type check_readonly = [{ readonly id: 1 }, { id: 1 }];
export type check_narrow = [ValueIfPresent<EventInfo | Profile>, -1 | 2];
export type check_shadow = [Keys<{ now: true }>, "now"];
export type check_empty = [Profile[never], never];
export type check_never = [keyof never, string | number | symbol];
export type check_unknown = [keyof unknown, never];
export type check_template = [`set:${keyof EventInfo}`, "set:value" | "set:kind"];

type Lookup<K extends keyof Profile> = Profile[K];
export type Lookup_ensures<K extends keyof Profile> =
    K extends "name" ? string :
    K extends "id" ? bigint :
    K extends "active" ? boolean : 0 | 1;
