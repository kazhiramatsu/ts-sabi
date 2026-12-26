export function byScale(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.toSorted((a, b) => a * c + 1n < b * c + 1n ? 1 : a * c + 1n > b * c + 1n ? -1 : 0);
}

function byScale_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    return result.length === xs.length
        && result.every((x, i) => result.every((y, j) => i >= j || x * c >= y * c))
        && xs.every(value => xs.filter(v => v === value).length === result.filter(v => v === value).length);
}
