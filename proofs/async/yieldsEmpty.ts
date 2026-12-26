export function* values(x: bigint): Generator<bigint, bigint, bigint> {
    if (x) { yield x; }
    return x;
}

function values_yields(x: bigint, value: bigint): boolean {
    return value === x;
}
