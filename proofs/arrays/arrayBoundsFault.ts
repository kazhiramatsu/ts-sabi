export function head(xs: readonly bigint[]): bigint | undefined {
    return xs[0];
}

function head_ensures(xs: readonly bigint[], result: bigint | undefined): boolean {
    return result === xs.at(0);
}
