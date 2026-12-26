const positive = (x: bigint): boolean => x > 0n;
const positive_ensures = (x: bigint, result: boolean): boolean => result === (1n <= x);

export function allPositive(xs: readonly bigint[]): boolean {
    return xs.every(positive);
}

function allPositive_ensures(xs: readonly bigint[], result: boolean): boolean {
    return result === !xs.some(x => x <= 0n);
}

export const containsText = (xs: readonly string[]): boolean => xs.some(Boolean);
const containsText_ensures = (xs: readonly string[], result: boolean): boolean =>
    result === !xs.every(s => s === "");

export function compact(xs: readonly bigint[]): readonly bigint[] {
    return xs.filter(Boolean);
}

function compact_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.every(Boolean) && (result.length === xs.length) === xs.every(x => x) &&
        (result.length > 0) === xs.some(x => x !== 0n);
}

const remainder = (x: bigint): bigint => x % 2n;
const remainder_ensures = (x: bigint, result: bigint): boolean =>
    result === x - 2n * (x / 2n);

// Callbacks returning a value are converted to boolean.
export const odds = (xs: readonly bigint[]): readonly bigint[] => xs.filter(remainder);

const odds_ensures = (xs: readonly bigint[], result: readonly bigint[]): boolean =>
    result.every(x => x % 2n !== 0n) && result.length <= xs.length;
