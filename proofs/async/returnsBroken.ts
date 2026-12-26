export function* use(x: bigint): Generator<bigint, bigint, bigint> {
    const y = yield x;
    return x;
}
function use_returns(x: bigint, sent: bigint, result: bigint): boolean {
    return result === sent;
}
