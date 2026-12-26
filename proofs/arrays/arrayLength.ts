export function count(xs: readonly bigint[]): number {
    return xs.length;
}

function count_ensures(values: readonly bigint[], result: number): boolean {
    return result === values.length;
}
