type A = { x?: 1 };
type B = { y?: 2 };

export type check_disjoint = [A, B];
export type check_overlap = [{ x: 1 }, { x?: 1; y?: 2 }];
export type check_required = [{ x?: 1 }, { x?: 1; y: 2 }];
export type check_undefined = [{ x?: undefined }, { x?: 1; y?: 2 }];
export type check_empty = [A, {}];

type View<T> = { id: T; note?: 1 };
export type View_ensures<T extends "x" | "y"> = { id: Extract<T, "x">; tag?: 2 };
