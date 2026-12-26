export function bounded(x: bigint): bigint {
    let total = 0n;
    outer: for (let i = 0n; i < x; ++i) {
        if (i === 5n) break outer;
        if (i === 0n) continue outer;
        total += 2n;
    }
    return total;
}

function bounded_ensures(x: bigint, result: bigint): boolean {
    return x <= 1n ? result === 0n : (x >= 5n ? result === 8n : result === 2n * (x - 1n));
}

function bounded_invariant(x: bigint, total: bigint, i: bigint): boolean {
    return i >= 0n && i <= 5n && (i === 0n || i <= x) && (i === 0n ? total === 0n : total === 2n * (i - 1n));
}
