// A transformed sequence is materialized before reducing it.
export function scaled(scale: bigint, xs: readonly bigint[]): bigint {
    return xs.map(x => x * scale).reduce((sum, value) => sum + value, 0n);
}

function scaled_ensures(scale: bigint, xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((acc, value) => acc + scale * value, 0n);
}

export function subtotal(low: bigint, xs: readonly bigint[]): bigint {
    return xs.filter(x => x >= low).reduce((sum, x) => sum + x, 0n);
}

function subtotal_ensures(low: bigint, xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((acc, x) => low <= x ? acc + x : acc, 0n);
}

export function excess(low: bigint, xs: readonly bigint[]): bigint {
    return xs.filter(x => x > low).map(x => x - low).reduce((sum, x) => sum + x, 0n);
}

function excess_ensures(low: bigint, xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((acc, x) => x > low ? acc + (x - low) : acc, 0n);
}
