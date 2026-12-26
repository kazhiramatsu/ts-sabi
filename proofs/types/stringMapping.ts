type Fields = { id: 1; readonly active: true; title?: "Hello" };
type Events<T> = { [K in keyof T as `on${Capitalize<K & string>}`]: T[K] };
type Fold<T> = { [K in keyof T as Lowercase<K & string>]: T[K] };

export type check_name = [Events<Fields>["onId"], 1];
export type check_optional = [Events<Fields>["onTitle"], "Hello" | undefined];
export type check_keys = [keyof Events<Fields>, "onId" | "onActive" | "onTitle"];
export type check_collision = [Fold<{ id: 1; ID: 2 }>["id"], 1 | 2];
export type check_upper = [Uppercase<"straße" | "café">, "STRASSE" | "CAFÉ"];
export type check_lower = [Lowercase<"İD">, "i\u0307d"];
export type check_suffix = [Capitalize<"ßeta">, "SSeta"];
export type check_head = [Uncapitalize<"URL">, "uRL"];
export type check_pair = [Uppercase<"a😀z">, "A😀Z"];
export type check_japanese = [Lowercase<"名前A">, "名前a"];
export type check_surrogate = [Capitalize<"\uD800x">, "\uD800x"];
export type check_empty = [Uncapitalize<"">, ""];
export type check_bottom = [Capitalize<never>, never];

type EventName<S extends "id" | "name" | "URL" | ""> = `on${Capitalize<S>}`;
export type EventName_ensures<S extends "id" | "name" | "URL" | ""> =
    S extends "id" ? "onId" : S extends "name" ? "onName" :
    S extends "URL" ? "onURL" : "on";
