export async function use(x: bigint): Promise<bigint> {
    let log = x;
    {
        using a = { [Symbol.dispose]() { log = log * 10n + 1n; } };
        await using b = { async [Symbol.asyncDispose]() { log = log * 10n + 2n; } };
        await using c = { [Symbol.dispose]() { log = log * 10n + 3n; } };
    }
    return log;
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === 1000n * x + 321n;
}
