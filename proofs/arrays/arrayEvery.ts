export function nonzero(xs: readonly bigint[]): boolean {
    return xs.every(x => x !== 0n);
}

function nonzero_ensures(values: readonly bigint[], result: boolean): boolean {
    return result === (values.findIndex(v => v === 0n) === -1);
}
