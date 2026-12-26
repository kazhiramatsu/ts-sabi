export async function* use(x: bigint): AsyncGenerator<bigint, bigint, bigint> {
    const y = yield await x;
    try {
        return await y;
    } finally {
        yield await y;
    }
}
function use_returns(x: bigint, sent: bigint, result: bigint): boolean {
    return result === sent;
}
