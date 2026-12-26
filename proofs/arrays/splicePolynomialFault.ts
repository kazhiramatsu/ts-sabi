export function badPolynomial(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.toSpliced(1, 2, c * (c - 1n) * (c + 1n) * (c - 2n) * (c + 2n));
}

function badPolynomial_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 1), 0n, ...xs.slice(2)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
