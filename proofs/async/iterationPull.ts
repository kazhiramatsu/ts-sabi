export async function use(x: bigint): Promise<bigint> {
    let log = 0n;
    const item = Promise.reject(x + 1n);
    const closing = Promise.resolve({ done: true as const, value: 0n });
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
            throw y;
        }
    } catch (e) {
        if (typeof e === "bigint") {
            return e + log;
        }
        throw e;
    }
    return log;
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === x + 13n;
}
