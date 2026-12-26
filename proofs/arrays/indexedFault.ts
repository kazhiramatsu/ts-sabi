export function omitIndex(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.map(v => v + c);
}

function omitIndex_ensures(xs: readonly bigint[], c: bigint, ys: readonly bigint[]): boolean {
    return ys.length === xs.length && ys.every((y, i) => y === xs[i] + c + BigInt(i));
}
