export async function* values(x: bigint): AsyncGenerator<bigint, bigint, bigint> {
    if (x) { yield await x; }
    return x;
}

function values_yields(x: bigint, value: bigint): boolean {
    return value === x;
}
