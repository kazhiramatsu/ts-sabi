type ElementOf<T> = T extends readonly (infer V)[] ? V : never;

export type check_frozen = [Readonly<1[]>, 1[]];
export type check_required = [ElementOf<Required<(1 | undefined)[]>>, 1 | undefined];
export type check_tuple = [ElementOf<Required<[1 | undefined]>>, 1];
export type check_never = [ElementOf<Required<undefined[]>>, never];

type Values<T> = ElementOf<Partial<ReadonlyArray<T>>>;
export type Values_ensures<T extends "a" | undefined> = T;
