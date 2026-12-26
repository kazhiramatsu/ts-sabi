export function bySquare(xs: readonly bigint[]): readonly bigint[] {
    return [...xs].sort((a, b) => a * a < b * b ? -1 : a * a > b * b ? 1 : 0);
}

function bySquare_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length
        && result.every((x, i) => result.every((y, j) => i >= j || x * x <= y * y))
        && xs.every(value => xs.filter(v => v === value).length === result.filter(v => v === value).length);
}
