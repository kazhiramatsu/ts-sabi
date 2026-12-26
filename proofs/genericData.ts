export interface Pair<T, U> {
    readonly T: T;
    readonly other: U;
}

type Projection = Pair<bigint, boolean>;
type Box<T> = { readonly value: T };
type Maybe<T> = T | undefined;
type Dense<T> = readonly T[];

export function select(p: Pair<bigint, boolean>, fallback: bigint): bigint {
    return p.other ? p.T : fallback;
}
function select_ensures(p: Projection, fallback: bigint, result: bigint): boolean {
    return p.other ? result === p.T : result === fallback;
}

export function unpack(box: Box<string>): string {
    return box.value;
}
function unpack_ensures(box: Box<string>, result: string): boolean {
    return result === box.value;
}

export function defaultValue(x: Maybe<bigint>): bigint {
    return x ?? 0n;
}
function defaultValue_ensures(x: Maybe<bigint>, result: bigint): boolean {
    return x === undefined ? result === 0n : result === x;
}

export function start(xs: ReadonlyArray<bigint>): Maybe<bigint> {
    return xs.at(0);
}
function start_ensures(xs: Dense<bigint>, result: Maybe<bigint>): boolean {
    return result === xs.at(0);
}
