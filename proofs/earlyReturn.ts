// The first match is observable even in an array with duplicates.
export function position(xs: readonly bigint[], needle: bigint): number {
    for (let i = 0; i < xs.length; ++i) {
        if (xs[i] === needle) return i;
    }
    return -1;
}

function position_ensures(xs: readonly bigint[], needle: bigint, result: number): boolean {
    return Object.is(result, xs.findIndex(x => x === needle));
}

export function above(min: bigint, xs: readonly bigint[]): bigint | undefined {
    for (const x of xs) {
        if (x > min) {
            return x;
        }
    }
    return undefined;
}

function above_ensures(min: bigint, xs: readonly bigint[], result: bigint | undefined): boolean {
    return result === xs.find(x => x > min);
}

export function contains(xs: readonly string[], key: string): boolean {
    for (const x of xs) {
        if (x === key) return true;
    }
    return false;
}

function contains_ensures(xs: readonly string[], key: string, result: boolean): boolean {
    return result === xs.some(x => x === key);
}

export function nonnegative(xs: readonly bigint[]): boolean {
    for (let j = 0; j < xs.length; j += 1) {
        if (xs[j] < 0n) return false;
    }
    return true;
}

function nonnegative_ensures(xs: readonly bigint[], result: boolean): boolean {
    return result === xs.every(x => x >= 0n);
}
