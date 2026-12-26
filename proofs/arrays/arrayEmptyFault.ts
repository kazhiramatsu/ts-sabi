export function emptyCase(xs: readonly bigint[]): boolean {
    return xs.every(x => x === 1n);
}

function emptyCase_ensures(xs: readonly bigint[], result: boolean): boolean {
    return result === xs.some(x => x === 1n);
}
