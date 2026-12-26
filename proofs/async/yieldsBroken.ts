export function* values(x: bigint): Generator<bigint, bigint, bigint> {
    try {
        yield x;
        yield x + 1n;
        return x - 2n;
    } finally {
        yield x * x;
    }
}
function values_yields(x: bigint, value: bigint): boolean {
    return x <= value && value <= x + 2n;
}
