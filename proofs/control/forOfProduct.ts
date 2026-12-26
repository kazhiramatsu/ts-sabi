export function product(values: readonly bigint[]): bigint {
    let acc: bigint = 1n;
    scan: for (const v of values) {
        if (v === 0n) {
            acc = 0n;
            break scan;
        }
        if (v === 1n) continue;
        acc *= v;
    }
    return acc;
}

function product_ensures(values: readonly bigint[], result: bigint): boolean {
    return result === values.reduce((a, x) => a * x, 1n);
}
