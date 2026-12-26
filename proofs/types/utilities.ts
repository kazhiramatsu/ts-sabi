type Profile = { readonly id: 1; tag?: "ok" | undefined; active: boolean | undefined };
type Choice = { kind: "x"; x: 1 } | { kind: "y"; y: 2 };
type EachKey<T> = T extends unknown ? keyof T : never;
type IsX<T> = T extends { kind: "x" } ? true : false;

export type check_optional = [Partial<Profile>["id"], 1 | undefined];
export type check_restore = [Required<Profile>["tag"], "ok"];
export type check_explicit = [Required<Profile>["active"], boolean | undefined];
export type check_single = [IsX<Pick<Choice, "kind">>, false];
export type check_common = [keyof Omit<Choice, "absent">, "kind"];
export type check_distribute = [EachKey<Readonly<Choice>>, "kind" | "x" | "y"];
export type check_extract = [Extract<Choice, { kind: "x" }>, { kind: "x"; x: 1 }];
export type check_record = [Record<"a" | "b", 1 | 2>, { a: 1 | 2; b: 1 | 2 }];
export type check_empty = [Record<never, unknown>, {}];
export type check_unknown = [NonNullable<unknown>, {}];
export type check_nullish = [NonNullable<null | undefined>, never];

type Select<K extends keyof Profile> = Pick<Profile, K>;
export type Select_ensures<K extends keyof Profile> = Omit<Profile, Exclude<keyof Profile, K>>;

type Present<T> = NonNullable<T>;
export type Present_ensures<T extends "a" | 2 | false | null | undefined> =
    Exclude<T, null | undefined>;
