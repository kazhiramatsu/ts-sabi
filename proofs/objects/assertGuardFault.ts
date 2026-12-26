function isAmount(x: bigint | number | null): x is bigint | number {
    return typeof x === "bigint";
}

export function assertAmount(x: bigint | number | null): asserts x is bigint | number {
    if (!isAmount(x)) {
        throw new TypeError("expected amount");
    }
}
