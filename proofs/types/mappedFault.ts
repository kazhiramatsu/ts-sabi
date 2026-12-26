type Input<T> = { [P in keyof T]?: T[P] };
type Copy<T> = { [P in keyof T]: T[P] };
type Choice = { kind: "left"; left: 1 } | { kind: "right"; right: 2 };
type Common = { [P in keyof Choice]: Choice[P] };
type AllKeys<T> = T extends unknown ? keyof T : never;

export type check_optional = [Input<{ id: 1 }>, { id: 1 | undefined }];
export type check_required = [{ id: 1 }, { readonly id: 1 }];
export type check_union = [AllKeys<Copy<Choice>>, AllKeys<Common>];

type Flag<K extends "a" | "b"> = { [P in "a" | "b"]: P extends K ? true : false };
export type Flag_ensures<K> = { a: ["a"] extends [K] ? true : false; b: false };
