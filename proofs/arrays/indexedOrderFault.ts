export function offset(xs: readonly bigint[]): readonly bigint[] {
    return xs.map((v, i) => v + BigInt(i)).map(v => v * 2n);
}

function offset_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length && result.every((v, i) => v === xs[i] * 2n + BigInt(i));
}
