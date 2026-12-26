export function wrongLast(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.map((x, i) => 8589934588n - 2n * BigInt(i) === 0n ? x + c : x);
}

function wrongLast_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    return result.length === xs.length && result.every((y, i) => y === xs[i]);
}
