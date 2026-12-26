export function override(x: bigint): bigint {
    try {
        return 3n / x;
    } finally {
        if (x === 0n) {
            return 7n;
        }
    }
}
function override_ensures(x: bigint, result: bigint): boolean {
    return result === (x === 0n ? 7n : 3n / x);
}
