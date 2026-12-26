type PathParts<T> = T extends `${infer Dir}/${infer Tail}` ? [Dir, Tail] : never;
type Locked<T> = [T] extends [`${infer Dir}/${infer Tail}`] ? [Dir, Tail] : false;
type Segments<T> = T extends `${infer K}/${infer K}` ? K : never;
type First<T> = T extends `${infer H}${infer Rest}` ? [H, Rest] : never;
type Adjacent<T> = [T] extends [`${infer H}${infer Rest}`] ? [H, Rest] : false;
type Tagged<T> = T extends `<${infer A}aa${infer B}>` ? [A, B] : "no";
type Slashes<T> = T extends `${infer A}/${infer B}/` ? [A, B] : "no";

export type check_path = [PathParts<"a/b/c">, ["a", "b/c"]];
export type check_empty = [PathParts<"/">, ["", ""]];
export type check_overlap = [Tagged<"<aaaa>">, ["", "aa"]];
export type check_affix = [Slashes<"a/">, "no"];
export type check_last = [Slashes<"a//">, ["a", ""]];
export type check_merge = [Segments<"a/b">, "a" | "b"];
export type check_join = [Locked<"a/b" | "c/d">, ["a" | "c", "b" | "d"]];
export type check_whole = [Locked<"a/b" | "other">, false];
export type check_none = [Locked<never>, [string, string]];
export type check_no_letters = [Adjacent<never>, [never, never]];
export type check_missing = [First<"">, never];
export type check_unit = [First<"あ">, ["あ", ""]];
export type check_pair = [First<"📦ok">, ["📦", "ok"]];
export type check_isolated = [First<"\uD83Dx">, ["\uD83D", "x"]];
export type check_shadow = ["x:y" extends `${infer A}:${infer B}` ? B : "no", "y"];

type Directory<T extends "a/b" | "c/d" | "a/b/c" | "other"> =
    T extends `${infer D}/${infer R}` ? D : never;
export type Directory_ensures<T> =
    (T extends "a/b" | "a/b/c" ? "a" : never) | (T extends "c/d" ? "c" : never);
