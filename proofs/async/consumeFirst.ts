async function* values(x: bigint): AsyncGenerator<bigint, bigint, undefined> {
    try {
        yield await x;
        return x;
    } finally {
        yield await (x + 1n);
        throw await (x + 2n);
    }
}
export async function first(x: bigint): Promise<bigint> {
    for await (const v of values(x)) {
        return v;
    }
    return 0n;
}
function first_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
