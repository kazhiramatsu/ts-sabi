const add = (x: bigint, y: bigint): bigint => x + y;
const add_ensures = (x: bigint, y: bigint, result: bigint): boolean => result - x === y;

export const sum = (xs: readonly bigint[]): bigint => xs.reduce(add, 0n);

function sum_ensures(xs: readonly bigint[], result: bigint): boolean {
    let expected = 0n;
    for (const value of xs) {
        expected = value + expected;
    }
    return expected === result;
}

const both = (x: boolean, y: boolean): boolean => x && y;
const both_ensures = (x: boolean, y: boolean, result: boolean): boolean =>
    result === !(!x || !y);

export function all(xs: readonly boolean[]): boolean {
    return xs.reduce(both, true);
}

function all_ensures(xs: readonly boolean[], result: boolean): boolean {
    return result === xs.every(x => x);
}

export function count(xs: readonly string[]): bigint {
    let n = 0n;
    for (const name of xs) {
        n = n + 1n;
    }
    return n;
}

function count_ensures(xs: readonly string[], result: bigint): boolean {
    return result === BigInt(xs.length);
}

// The caller uses the checked count invariant.
export const isEmpty = (xs: readonly string[]): boolean => count(xs) === 0n;
const isEmpty_ensures = (xs: readonly string[], result: boolean): boolean =>
    result === (xs.length === 0);
