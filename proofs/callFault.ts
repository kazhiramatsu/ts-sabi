function takeFirst(kept: bigint, unused: bigint): bigint {
    return kept;
}

function takeFirst_ensures(x: bigint, y: bigint, r: bigint): boolean {
    return r === x;
}

// The ignored argument still runs. Its division fails at x = 0n.
export function eager(x: bigint): bigint {
    return takeFirst(x, 1n / x);
}

function eager_ensures(x: bigint, r: bigint): boolean {
    return r === x;
}

// Both arguments fail at the first witness. The conversion comes first.
export function conversionFirst(x: number): bigint {
    return takeFirst(BigInt(x), 1n / 0n);
}

function conversionFirst_ensures(x: number, r: bigint): boolean {
    return true;
}

export function divisionFirst(x: number): bigint {
    return takeFirst(1n / 0n, BigInt(x));
}

function divisionFirst_ensures(x: number, r: bigint): boolean {
    return true;
}
