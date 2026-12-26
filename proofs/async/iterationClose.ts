export async function use(x: bigint): Promise<bigint> {
    let log = 0n;
    const item = Promise.resolve({ done: false as const, value: x + 1n });
    const closing = Promise.reject(x + 5n);
    const source: AsyncIterable<bigint> = {
        [Symbol.asyncIterator]() {
            log = log * 10n + 1n;
            return {
                next() {
                    log = log * 10n + 2n;
                    return item;
                },
                return() {
                    log = log * 10n + 4n;
                    return closing;
                }
            };
        }
    };
    try {
        for await (const y of source) {
            log = log * 10n + 3n;
            return y + log;
        }
    } catch (e) {
        if (typeof e === "bigint") {
            throw e + log;
        }
        throw e;
    }
    return log;
}
function use_rejects(x: bigint, reason: bigint): boolean {
    return reason === x + 1239n;
}
