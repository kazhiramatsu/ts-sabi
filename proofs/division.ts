// The signed remainder is specified without using division or remainder.
export function divide(a: bigint, b: bigint): bigint {
    if (b === 0n) return 0n;
    return a / b;
}

function divide_ensures(a: bigint, b: bigint, quotient: bigint): boolean {
    if (b === 0n) return quotient === 0n;
    const r = a - quotient * b;
    const size = b < 0n ? -b : b;
    return -size < r && r < size &&
        (a >= 0n ? r >= 0n : r <= 0n);
}

// A nonnegative remainder in [0, |b|) for either sign of the divisor.
export function normalize(a: bigint, b: bigint): bigint {
    if (b === 0n) return a;
    const r = a % b;
    if (r >= 0n) return r;
    return b < 0n ? r - b : r + b;
}

function normalize_ensures(a: bigint, b: bigint, result: bigint): boolean {
    if (b === 0n) return result === a;
    const size = b < 0n ? -b : b;
    const r = a % b;
    return 0n <= result && result < size && (result === r || result === r + size);
}
