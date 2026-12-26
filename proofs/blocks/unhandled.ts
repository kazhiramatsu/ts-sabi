export function bubble(x: bigint): bigint {
    try {
        return x;
    } finally {
        if (x === 1n) {
            throw -42n;
        }
    }
}
function bubble_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
