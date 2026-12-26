export type check_first = [Capitalize<"userID">, "USERID"];
export type check_merge = [Uppercase<"a" | "A">, "A"];
export type check_expand = [Uppercase<"ß">, "ẞ"];
export type check_dot = [Lowercase<"İ">, "i"];
export type check_tail = [Uncapitalize<"ABC">, "abc"];

type Title<S extends "a" | "b"> = Capitalize<S>;
export type Title_ensures<S extends "a" | "b"> = S extends "a" ? "A" : "b";
