export function nested(x: bigint): bigint {
    let value = x;
    try {
        try {
            value *= 2n;
            throw value;
        } finally {
            value++;
        }
    } catch {
        const result = value - 3n;
        return result;
    } finally {
        value = 0n;
    }
}
function nested_ensures(x: bigint, result: bigint): boolean {
    return result === x + x - 2n;
}
