export async function use(x: bigint): Promise<bigint> {
    let log = 0n;
    const stack = new AsyncDisposableStack();
    stack.use({
        async [Symbol.asyncDispose]() {
            log = log * 10n + 1n;
            throw x + 1n;
        }
    });
    stack.adopt(x + 2n, async (value) => {
        log = log * 10n + 2n;
        throw value;
    });
    const moved = stack.move();
    if (!stack.disposed || moved.disposed) {
        throw 0n;
    }
    moved.defer(async () => {
        if (!moved.disposed) {
            throw 0n;
        }
        await moved.disposeAsync();
        log = log * 10n + 3n;
    });
    try {
        await moved.disposeAsync();
    } catch (e) {
        if (e instanceof SuppressedError) {
            const newest: bigint = e.error;
            const older: bigint = e.suppressed;
            return log + newest * 10n + older;
        }
        if (typeof e === "bigint") {
            return log + e;
        }
        throw e;
    }
    await moved.disposeAsync();
    return log;
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === 11n * x + 333n;
}
