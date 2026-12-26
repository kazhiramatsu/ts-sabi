export async function use(x: bigint): Promise<bigint> {
    let log = 0n;
    const resource = {
        async [Symbol.asyncDispose]() {
            log = log * 10n + 4n;
            throw x + 11n;
        }
    };
    const item = Promise.resolve({ done: false as const, value: resource });
    const closing = Promise.reject(x + 13n);
    const source: AsyncIterable<AsyncDisposable> = {
        [Symbol.asyncIterator]() {
            log = log * 10n + 1n;
            return {
                next() {
                    log = log * 10n + 2n;
                    return item;
                },
                return() {
                    log = log * 10n + 5n;
                    return closing;
                }
            };
        }
    };
    try {
        for await (await using r of source) {
            log = log * 10n + 3n;
            throw x + 7n;
        }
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
    return log;
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === 11n * x + 12426n;
}
