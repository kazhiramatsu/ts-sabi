export function first(xs: readonly bigint[]): bigint | undefined {
    return xs.at(0);
}

function first_ensures(xs: readonly bigint[], result: bigint | undefined): boolean {
    return result === xs[0];
}
