type PathParts<T> = T extends `${infer Dir}/${infer Tail}` ? [Dir, Tail] : never;
type First<T> = T extends `${infer H}${infer Rest}` ? H : false;
type Segments<T> = T extends `${infer K}/${infer K}` ? K : never;

export type check_late = [PathParts<"a/b/c">, ["a/b", "c"]];
export type check_first = [First<"📦ok">, "\uD83D"];
export type check_merge = [Segments<"a/b">, "a"];
export type check_empty = [First<"">, ""];
export type check_separator = [PathParts<"ab">, never];

type Last<T extends "x/y" | "x/y/z"> =
    T extends `${infer D}/${infer R}` ? R : never;
export type Last_ensures<T> = T extends "x/y" ? "y" : "z";
