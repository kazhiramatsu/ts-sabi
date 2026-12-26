type Division =
    | { readonly ok: false }
    | { readonly ok: true; readonly quotient: bigint; readonly remainder: bigint };

export function tryDivide(a: bigint, b: bigint): Division {
    if (b === 0n) return { ok: false };
    const quotient = a / b;
    return { remainder: a % b, ok: true, quotient };
}

function tryDivide_ensures(a: bigint, b: bigint, result: Division): boolean {
    if (b === 0n) return !result.ok;
    if (!result.ok) return false;
    const r = result.remainder;
    const size = b < 0n ? -b : b;
    return b * result.quotient + r === a &&
        -size < r && r < size && (a >= 0n ? r >= 0n : r <= 0n);
}

export function quotientOr(a: bigint, b: bigint, fallback: bigint): bigint {
    const result = tryDivide(a, b);
    return result.ok ? result.quotient : fallback;
}

function quotientOr_ensures(a: bigint, b: bigint, fallback: bigint, value: bigint): boolean {
    return b === 0n ? value === fallback : value === a / b;
}

type Interval = { readonly low: bigint; readonly high: bigint };

function ordered(x: bigint, y: bigint): Interval {
    return x <= y ? { low: x, high: y } : { high: x, low: y };
}

function ordered_ensures(x: bigint, y: bigint, result: Interval): boolean {
    return result.low <= result.high &&
        ((result.low === x && result.high === y) || (result.low === y && result.high === x));
}

function difference(xs: Interval): bigint {
    return xs.high - xs.low;
}

function difference_ensures(xs: Interval, result: bigint): boolean {
    return result + xs.low === xs.high;
}

export function gap(x: bigint, y: bigint): bigint {
    return difference(ordered(x, y));
}

function gap_ensures(x: bigint, y: bigint, result: bigint): boolean {
    return result >= 0n && (result === x - y || result === y - x);
}
