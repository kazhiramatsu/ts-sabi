// A matching element must be nonzero. A failing expression in the
// selected return may not be hidden by an otherwise valid fallback.
export function firstRate(values: readonly bigint[]): bigint {
    for (const divisor of values) {
        if (divisor !== 0n) return 100n / divisor;
    }
    return 0n;
}

function firstRate_ensures(values: readonly bigint[], result: bigint): boolean {
    const d = values.find(x => x !== 0n);
    return result === (d === undefined ? 0n : 100n / d);
}

export function atZero(xs: readonly bigint[]): number {
    for (let i = 0; i < xs.length; i = i + 1) {
        if (xs[i] === 0n) return i;
    }
    return -1;
}

function atZero_ensures(xs: readonly bigint[], result: number): boolean {
    return (result >= 0) === xs.some(x => x === 0n);
}
