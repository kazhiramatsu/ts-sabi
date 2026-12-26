export function assertPresent(x: unknown): asserts x {
    if (x == null) {
        throw x;
    }
}
