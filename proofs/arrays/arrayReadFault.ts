export function relative(xs: readonly bigint[], i: number): bigint | undefined {
    return xs.at(i);
}

function relative_ensures(xs: readonly bigint[], i: number, result: bigint | undefined): boolean {
    return result === (Number.isInteger(i) && i >= 0 && i < xs.length ? xs[i] : undefined);
}
