// All integer-valued numbers, including integers outside the safe range.
export function integerOrZero(x: number): bigint {
    return Number.isInteger(x) ? BigInt(x) : 0n;
}

function integerOrZero_ensures(x: number, result: bigint): boolean {
    return Number.isInteger(x) ? Number(result) === x : result === 0n;
}

// The endpoints themselves are representable.
export function bounded(x: bigint): number {
    if (x < -9007199254740992n || x > 9007199254740992n) return 0;
    return Number(x);
}

function bounded_ensures(x: bigint, result: number): boolean {
    if (x >= -9007199254740992n && x <= 9007199254740992n) {
        return BigInt(result) === x;
    }
    return Object.is(result, 0);
}

export const isExactAndSafe = (x: number): boolean =>
    Number.isSafeInteger(x);

const isExactAndSafe_ensures = (x: number, result: boolean): boolean =>
    result === (Number.isInteger(x) && BigInt(x) > -9007199254740992n &&
        BigInt(x) < 9007199254740992n);

export function size(xs: readonly string[]): number {
    return xs.length;
}

function size_ensures(xs: readonly string[], result: number): boolean {
    return Object.is(result, Number(BigInt(xs.length)));
}
