export async function* stream(x: bigint): AsyncGenerator<bigint, bigint, bigint> {
    try {
        const sent = yield await (x * 2n);
        if (sent) {
            yield await sent;
        }
        return await (x + 1n);
    } finally {
        yield -x;
    }
}
