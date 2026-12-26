export function checked(x: bigint): bigint {
    try {
        if (x < 0n) throw x;
        return x;
    } finally {
        if (x === -1n) throw 7n;
    }
}

function checked_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
