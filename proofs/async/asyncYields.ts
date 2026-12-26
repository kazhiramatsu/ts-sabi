export async function* values(x: bigint): AsyncGenerator<bigint, bigint, bigint> {
    try {
        yield await x;
        yield x + 1n;
        return await (x - 2n);
    } finally {
        yield await (2n + x);
    }
}
function values_yields(x: bigint, value: bigint): boolean {
    return x <= value && value <= x + 2n;
}
