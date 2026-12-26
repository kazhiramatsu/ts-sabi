async function* values(x: bigint): AsyncGenerator<bigint, bigint, undefined> {
    try {
        yield await x;
        yield x + 1n;
        return x;
    } finally {
        yield await (x + 2n);
    }
}
export async function sum(x: bigint): Promise<bigint> {
    let total = 0n;
    for await (const v of values(x)) {
        total += v;
    }
    return total;
}
function sum_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 3n;
}
