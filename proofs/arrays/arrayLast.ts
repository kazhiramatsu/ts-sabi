export function last(xs: readonly bigint[]): bigint | undefined {
    return xs.at(-1);
}

function last_ensures(xs: readonly bigint[], result: bigint | undefined): boolean {
    return xs.length === 0 ? result === undefined : result === xs[xs.length - 1];
}
