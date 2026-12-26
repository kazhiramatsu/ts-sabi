// The index is a number, including when it also names a bracket key.
export function positions(xs: readonly string[]): readonly number[] {
    return xs.map((s, i) => i);
}

function positions_ensures(xs: readonly string[], result: readonly number[]): boolean {
    return result.length === xs.length && xs.every((s, i) => Object.is(result[i], i));
}

export function weighted(xs: readonly bigint[]): readonly bigint[] {
    return xs.map((x, i) => x + BigInt(i));
}

function weighted_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length && xs.every((x, i) => result[i] - BigInt(i) === x);
}

export function zip(xs: readonly bigint[], ys: readonly bigint[]): readonly bigint[] {
    return xs.length === ys.length ? xs.map((x, i) => x + ys[i]) : [];
}

function zip_ensures(xs: readonly bigint[], ys: readonly bigint[], result: readonly bigint[]): boolean {
    if (xs.length !== ys.length) return result.length === 0;
    return result.length === xs.length && xs.every((x, i) => result[i] === ys[i] + x);
}
