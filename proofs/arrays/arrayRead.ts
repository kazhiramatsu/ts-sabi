export function lookup(xs: readonly bigint[], i: number): bigint | undefined {
    if (Number.isInteger(i) && i >= 0 && i < xs.length) return xs[i];
    return undefined;
}

function lookup_ensures(xs: readonly bigint[], i: number, result: bigint | undefined): boolean {
    return Number.isInteger(i) && i >= 0 && i < xs.length
        ? result === xs.at(i)
        : result === undefined;
}
