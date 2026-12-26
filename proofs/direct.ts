// This file also passes --require-source. Lean reads each implementation
// and each contract from the original file before proving equivalence.
export function distance(x: bigint, y: bigint): bigint {
    const difference = x - y;
    if (difference < 0n) return -difference;
    return difference;
}

function distance_ensures(left: bigint, right: bigint, result: bigint): boolean {
    return result >= 0n && (result === left - right || result === right - left);
}

const inRange = (x: bigint, lo: bigint, hi: bigint): boolean =>
    lo <= x && x <= hi;

const inRange_ensures = (x: bigint, lo: bigint, hi: bigint, r: boolean): boolean =>
    r === !(x < lo || x > hi);

export function clamp(x: bigint, low: bigint, high: bigint): bigint {
    return x < low ? low : x > high ? high : x;
}

function clamp_ensures(x: bigint, low: bigint, high: bigint, r: bigint): boolean {
    if (high < low) return x < low ? r === low : r === high;
    return low <= r && r <= high && (r === low || r === x || r === high)
        && (x > low || r === low) && (x < high || r === high)
        && (x <= low || x >= high || r === x);
}

const concat = (a: string, b: string): string =>
    BigInt(a.length) + 2n + BigInt(b.length) <= 9007199254740991n ? (a + "🎵") + b : "";
const concat_ensures = (a: string, b: string, result: string): boolean =>
    result === (BigInt(a.length) + 2n + BigInt(b.length) <= 9007199254740991n
        ? a + ("\ud83c\udfb5" + b) : "");

function zeroOrIdentity(x: number, keep: boolean): number {
    if (keep) { return x; }
    return 0;
}

function zeroOrIdentity_ensures(x: number, keep: boolean, r: number): boolean {
    return keep ? (x !== x ? r !== r : r === x) : r === 0;
}

const isIntegerKind = (x: bigint | boolean): x is bigint => typeof x === "bigint";
