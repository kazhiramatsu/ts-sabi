type F = (id: 1, verbose: boolean) => "ok";

export type check_p = [Parameters<F>, [1, boolean]];
export type check_r = [ReturnType<F>, "ok"];
export type check_arity = [Parameters<F>["length"], 2];
export type check_second = [Parameters<F>[1], boolean];

type Empty = () => never;
export type check_empty = [Parameters<Empty>, []];
export type check_bottom = [ReturnType<Empty>, never];

type Key = "left" | "right";
type Load = (key: Key, retry: 0 | 1, tag: string | undefined) => { readonly key: Key; hit?: 1 };
type Args = Parameters<Load>;
export type Args_ensures = [Key, 0 | 1, string | undefined];
export type check_tag = [Args[2], string | undefined];
export type check_key = [ReturnType<Load>["key"], Key];
export type check_response = [ReturnType<Load>, { readonly key: Key; hit?: 1 }];

type PickArg<I extends 0 | 1 | 2> = Args[I];
export type PickArg_ensures<I extends 0 | 1 | 2> =
    [I] extends [never] ? Args[number] :
    I extends 0 ? Key : I extends 1 ? 0 | 1 : string | undefined;
