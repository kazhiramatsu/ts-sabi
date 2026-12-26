export async function* use(x: bigint): AsyncGenerator<bigint, bigint, bigint> {
    const y = yield await x;
    return y;
}
