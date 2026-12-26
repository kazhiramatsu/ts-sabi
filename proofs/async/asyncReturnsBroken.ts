export async function* use(x: bigint): AsyncGenerator<bigint, bigint, bigint> {
    const y = yield await x;
    return x;
}
function use_returns(x: bigint, sent: bigint, result: bigint): boolean {
    return result === sent;
}
