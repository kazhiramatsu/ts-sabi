export function choose(x: bigint): bigint {
    try {
        if (x < 0n) {
            throw x;
        }
        return x;
    } finally {
        if (x === 0n) {
            throw 1n;
        }
    }
}
function choose_ensures(x: bigint, result: bigint): boolean {
    return x > 0n && result === x;
}
function choose_throws(x: bigint, reason: bigint): boolean {
    return x <= 0n && reason === (x === 0n ? 1n : x);
}
