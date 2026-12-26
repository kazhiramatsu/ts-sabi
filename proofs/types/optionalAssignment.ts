type Base = { id: 1 };
type Tagged = { readonly id: 1; tag?: "tag" };
type A = { x?: 1 };
type B = { y?: 2 };

export type check_omitted = [Base, Tagged];
export type check_weak_left = [A, {}];
export type check_weak_right = [{}, B];
export type check_overlap = [{ x?: 1; y?: 2 }, { x?: 1; z?: 3 }];
export type check_undefined = [{ x?: 1 | undefined }, { x?: 1; y?: never }];
export type check_utility = [Partial<Tagged>, Partial<Base>];

type View<T> = { id: T; readonly note?: "old" };
export type View_ensures<T extends 1 | 2 | undefined> = { readonly id: T; active?: boolean };
