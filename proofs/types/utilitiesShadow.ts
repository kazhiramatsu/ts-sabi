type Pick<T, K> = K;
type Exclude<T, U> = U;
type Local<Required> = Required;
type Input = { id: 1; other: 2 };

export type check_pick = [Pick<Input, "id">, "id"];
export type check_exclude = [Exclude<1 | 2, 2>, 2];
export type check_bound = [Local<false>, false];
export type check_library = [Omit<Input, "other">, { id: 1 }];
