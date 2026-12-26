// The index is still in scope after the final failed comparison.
export function mean(xs: readonly bigint[]): bigint {
    if (xs.length === 0) return 0n;
    let i = 0;
    let sum = 0n;
    while (i < xs.length) {
        sum += xs[i];
        i++;
    }
    return sum / BigInt(i);
}

function mean_ensures(xs: readonly bigint[], result: bigint): boolean {
    if (xs.length === 0) return result === 0n;
    return result === xs.reduce((sum, x) => sum + x, 0n) / BigInt(xs.length);
}

export function acceptedLength(xs: readonly boolean[]): number {
    let ok = true;
    let i = 0;
    while (i < xs.length) {
        ok &&= xs[i];
        i += 1;
    }
    return ok ? i : -1;
}

function acceptedLength_ensures(xs: readonly boolean[], result: number): boolean {
    return Object.is(result, xs.every(x => x) ? xs.length : -1);
}

export function below(limit: bigint, items: readonly bigint[]): bigint {
    return BigInt(items.filter(x => x < limit).length);
}

function below_ensures(limit: bigint, items: readonly bigint[], result: bigint): boolean {
    let count = 0n;
    let k = 0;
    while (k < items.length) {
        const next = items[k];
        if (next < limit) count += 1n;
        ++k;
    }
    return result === count && k === items.length;
}
