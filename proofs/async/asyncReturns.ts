export async function* use(x: bigint): AsyncGenerator<bigint, bigint, bigint> {
    const y = yield await x;
    return y;
}
function use_returns(x: bigint, sent: bigint, result: bigint): boolean {
    return result === sent;
}
