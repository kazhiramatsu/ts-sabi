// Same external results as ../recursion.ts. Change the recurrence bodies
// and replace one recursive function by a direct calculation.
export function triangular(n: bigint): bigint {
    if (n <= 0n) return 0n;
    return triangular(n - 1n) + n;
}

function triangular_ensures(n: bigint, result: bigint): boolean {
    return n <= 0n ? result === 0n : 2n * result === n * (n + 1n);
}

export function sumOfOdds(n: bigint): bigint {
    if (n <= 0n) return 0n;
    return (n + n - 1n) + sumOfOdds(n - 1n);
}

function sumOfOdds_ensures(n: bigint, result: bigint): boolean {
    return result === (n <= 0n ? 0n : n * n);
}

export function agrees(n: bigint): boolean {
    return n <= 0n ? sumOfOdds(n) === triangular(n)
        : 2n * triangular(n) - n === sumOfOdds(n);
}

function agrees_ensures(n: bigint, result: boolean): boolean {
    return result;
}

export const magnitudeOfCount = (x: bigint): bigint => x >= 0n ? x : -x;
const magnitudeOfCount_ensures = (x: bigint, result: bigint): boolean =>
    result >= 0n && (result === x || result === -x);
