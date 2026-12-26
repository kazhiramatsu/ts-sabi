type Choice = { kind: "x"; x: 1 } | { kind: "y"; y: 2 };
type IsX<T> = T extends { kind: "x" } ? true : false;

export type check_union = [IsX<Pick<Choice, "kind">>, boolean];
export type check_restored = [Required<Partial<{ id: 1 | undefined }>>["id"], 1 | undefined];
export type check_absent = [NonNullable<null | undefined>, never];
export type check_broad = [Exclude<string, "x">, never];

type Present<T> = NonNullable<T>;
export type Present_ensures<T extends "a" | null | undefined> = Exclude<T, null>;
