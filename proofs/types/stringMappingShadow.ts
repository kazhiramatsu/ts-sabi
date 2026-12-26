type Uppercase<S> = S;
type Lowercase<S> = 1;
type Capitalize<S> = [S, S];
type Uncapitalize<S> = 2;

export type check_upper = [Uppercase<"abc">, "abc"];
export type check_lower = [Lowercase<"ABC">, 1];
export type check_duo = [Capitalize<"x">, ["x", "x"]];
export type check_param<Uppercase extends "z"> = [Uppercase, Uppercase];
export type check_skip = [Uncapitalize<"ABC">, 2];
