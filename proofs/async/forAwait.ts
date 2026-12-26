export async function use(xs: AsyncIterable<bigint>): Promise<bigint> {
    for await (const x of xs) {
        if (x < 0n) { throw x; }
        return x + 1n;
    }
    return 0n;
}
