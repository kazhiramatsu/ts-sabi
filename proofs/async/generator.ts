export function* stream(x: bigint): Generator<bigint, bigint, bigint> {
    try {
        const sent = yield x;
        if (sent) {
            yield sent;
        }
        return x + 1n;
    } finally {
        yield -x;
    }
}
