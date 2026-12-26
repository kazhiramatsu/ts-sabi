export function squareIndex(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.map((x, i) => x + BigInt(i) + c).map(v => v * v);
}

function squareIndex_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    return result.length === xs.length && result.every((y, i) => y === (xs[i] + BigInt(i)) * (xs[i] + BigInt(i)) + 2n * (xs[i] + BigInt(i)) * c + c * c);
}
