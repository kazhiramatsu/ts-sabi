export function first(x: bigint): bigint {
    return x - 1n;
}
function first_ensures(x: bigint, result: bigint): boolean {
    return result + 1n === x;
}

export function last(x: bigint): bigint {
    return first(x), first(x + 2n);
}
function last_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}

export function grouped(x: bigint, take: boolean): bigint {
    const v = (first(x), take ? x : x + 1n);
    return v - x;
}
function grouped_ensures(x: bigint, take: boolean, result: bigint): boolean {
    return result === (take ? 0n : 1n);
}

export function ignore(x: bigint): undefined {
    ;
    debugger;
    void first(x);
    first(x);
    return void (x + 1n);
}
function ignore_ensures(x: bigint, result: undefined): boolean {
    return result === undefined;
}

export function identity(x: number): number {
    return +x;
}
function identity_ensures(x: number, result: number): boolean {
    return Object.is(x, result);
}
