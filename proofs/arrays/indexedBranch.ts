export function clip(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.map((v, i) => BigInt(i) < c ? -v : v);
}

function clip_ensures(values: readonly bigint[], n: bigint, ys: readonly bigint[]): boolean {
    return ys.length === values.length && ys.every((y, i) => y === (BigInt(i) >= n ? values[i] : -values[i]));
}
