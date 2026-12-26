export function scale(x: bigint): bigint {
    let i: bigint = x;
    let total = 0n;
    while (i > 0n) {
        i--;
        total += 3n;
    }
    return total;
}

function scale_ensures(x: bigint, result: bigint): boolean {
    return x > 0n ? result === 3n * x : result === 0n;
}

function scale_invariant(x: bigint, i: bigint, total: bigint): boolean {
    return x > 0n ? i >= 0n && total === 3n * (x - i) : i === x && total === 0n;
}
