function isImpossible(value: unknown): value is never {
    return false;
}

export function assertImpossible(x: unknown): asserts x is never {
    if (!isImpossible(x)) {
        throw new Error("always");
    }
}
