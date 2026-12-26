// Same API as earlyReturn.ts, implemented with native queries.
export function position(xs: readonly bigint[], needle: bigint): number {
    return xs.findIndex(x => x === needle);
}

function position_ensures(xs: readonly bigint[], needle: bigint, result: number): boolean {
    return Object.is(result, xs.findIndex(x => x === needle));
}

export function above(min: bigint, xs: readonly bigint[]): bigint | undefined {
    return xs.find(x => x > min);
}

function above_ensures(min: bigint, xs: readonly bigint[], result: bigint | undefined): boolean {
    return result === xs.find(x => x > min);
}

export function contains(xs: readonly string[], key: string): boolean {
    return xs.some(x => x === key);
}

function contains_ensures(xs: readonly string[], key: string, result: boolean): boolean {
    return result === xs.some(x => x === key);
}

export function nonnegative(xs: readonly bigint[]): boolean {
    return xs.every(x => x >= 0n);
}

function nonnegative_ensures(xs: readonly bigint[], result: boolean): boolean {
    return result === xs.every(x => x >= 0n);
}
