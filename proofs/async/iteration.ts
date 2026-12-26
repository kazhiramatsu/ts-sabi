export async function use(x: bigint): Promise<bigint> {
    let log = 0n;
    const item = Promise.resolve({ done: false as const, value: x + 1n });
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
            break;
        }
    } catch (e) {
        if (typeof e === "bigint") {
            throw e + log;
        }
        throw e;
    }
    return log + x;
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1234n;
}
