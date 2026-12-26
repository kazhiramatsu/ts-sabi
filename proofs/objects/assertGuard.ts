function isText(value: unknown): value is string {
    return typeof value === "string";
}

export function assertText(x: unknown): asserts x is string {
    if (!isText(x)) {
        throw new TypeError("expected text");
    }
    if (!x) {
        throw new RangeError("empty text");
    }
}
