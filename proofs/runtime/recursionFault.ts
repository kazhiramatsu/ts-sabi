export function overcount(n: bigint): bigint {
    if (n <= 0n) return 0n;
    return 2n + overcount(n - 1n);
}

function overcount_ensures(n: bigint, r: bigint): boolean {
    return r === (n > 0n ? n : 0n);
}

export function divide(n: bigint): bigint {
    if (n <= 0n) return 0n;
    return divide(n - 1n) + 1n / (n - 1n);
}

function divide_ensures(n: bigint, r: bigint): boolean {
    return true;
}

export function count(n: bigint): bigint {
    if (n <= 0n) return 0n;
    return count(n - 1n) + 1n;
}

function count_ensures(n: bigint, r: bigint): boolean {
    return r === (n <= 0n ? 0n : n);
}
