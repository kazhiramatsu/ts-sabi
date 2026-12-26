export function assertObject(value: unknown): asserts value is object {
    if (value === null) {
        throw new TypeError("null object");
    }
    if (typeof value !== "object" && typeof value !== "function") {
        throw new TypeError("expected object");
    }
}
