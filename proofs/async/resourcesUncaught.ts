export async function release(x: bigint): Promise<bigint> {
    let log = x;
    {
        await using a = { [Symbol.dispose]() { log = log + 1n; throw log; } };
    }
    return log;
}
function release_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}
