export function* relay(xs: Iterable<bigint, bigint, bigint>): Generator<bigint, bigint, bigint> {
    try {
        const last = yield* xs;
        yield last;
        return last;
    } finally {
        yield -1n;
    }
}
