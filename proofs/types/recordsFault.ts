type A = { readonly id: 1; left: "a" };
type B = { readonly id: 2; right: "b" };

export type check_common = [keyof (A | B), "id" | "left"];
export type check_index = [(A | B)["id"], 1 | 2];
export type check_extra = [A, { id: number }];

type Table = { ok: true; retries: 0 | 1 };
type Field<K extends keyof Table> = Table[K];
export type Field_ensures<K extends keyof Table> = K extends "ok" ? true : 0;
