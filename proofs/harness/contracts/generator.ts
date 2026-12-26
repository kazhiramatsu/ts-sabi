export function* use(x: bigint): Generator<bigint, bigint, bigint> {
    const y = yield x;
    return y;
}
