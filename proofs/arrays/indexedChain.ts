export function scale(values: readonly bigint[]): readonly bigint[] {
    return values.map((x, i) => x - BigInt(i)).map(x => x * 2n).map((x, i) => x + BigInt(i));
}

function scale_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length && result.every((v, j) => v === 2n * xs[j] - BigInt(j));
}
