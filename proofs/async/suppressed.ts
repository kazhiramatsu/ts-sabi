export async function use(x: bigint): Promise<bigint> {
    let log = x;
    try {
        using a = { [Symbol.dispose]() { log = log * 10n + 1n; throw x + 1n; } };
        await using b = { async [Symbol.asyncDispose]() { log = log * 10n + 2n; throw x + 2n; } };
        throw x;
    } catch (e) {
        if (e instanceof SuppressedError && e.suppressed instanceof SuppressedError && !(e.suppressed.suppressed instanceof SuppressedError)) {
            return log + e.error * 100n + e.suppressed.error * 10n + e.suppressed.suppressed;
        }
        throw e;
    }
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === 211n * x + 141n;
}
