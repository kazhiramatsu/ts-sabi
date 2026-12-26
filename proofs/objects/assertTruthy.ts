export function assertPresent(x: unknown): asserts x {
    if (!x) {
        throw x;
    }
}
