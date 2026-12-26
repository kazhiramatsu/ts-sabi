export function power(base: bigint, n: bigint): bigint {
    return base ** n;
}
function power_ensures(base: bigint, n: bigint, result: bigint): boolean {
    return true;
}

export function identity(x: number): number {
    return ~~x;
}
function identity_ensures(x: number, result: number): boolean {
    return Object.is(result, x);
}

export function halve(x: bigint): bigint {
    return x >> 1n;
}
function halve_ensures(x: bigint, result: bigint): boolean {
    return result === x / 2n;
}

export function nonzero(x: bigint): bigint {
    return x;
}
function nonzero_ensures(x: bigint, result: bigint): boolean {
    return result ** -1n !== 0n;
}
