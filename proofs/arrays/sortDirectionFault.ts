export function wrongDirection(xs: readonly bigint[]): readonly bigint[] {
    return xs.toSorted((a, b) => a < b ? -1 : a > b ? 1 : 0);
}

function wrongDirection_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length
        && result.every((x, i) => result.every((y, j) => i >= j || x >= y))
        && xs.every(value => xs.filter(v => v === value).length === result.filter(v => v === value).length);
}
