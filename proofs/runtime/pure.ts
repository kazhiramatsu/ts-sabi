type Amount = bigint | null | undefined;

function amountOrZero(x: Amount): bigint {
    return x ?? 0n;
}

function amountOrZero_ensures(x: Amount, result: bigint): boolean {
    return x == null ? result === 0n : result === x;
}

export function distance(x: bigint, y: bigint): bigint {
    let delta = x - y;
    if (delta < 0n) return -delta;
    return delta;
}

function distance_ensures(x: bigint, y: bigint, result: bigint): boolean {
    return result >= 0n && (result === x - y || result === y - x);
}

export function magnitude(x: Amount): bigint {
    const amount = amountOrZero(x);
    return distance(amount, 0n);
}

function magnitude_ensures(x: Amount, result: bigint): boolean {
    if (x == null) return result === 0n;
    return result === (x < 0n ? -x : x);
}
