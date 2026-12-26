// Array equality here means the same length and the same elements
// at every position, including the signs of zeros in number arrays.
export const copy = (xs: readonly number[]): readonly number[] => [...xs];

function copy_ensures(xs: readonly number[], result: readonly number[]): boolean {
    return xs.length === result.length && xs.every((x, i) => Object.is(x, result[i]));
}

const inc = (x: bigint): bigint => x + 1n;
const inc_ensures = (x: bigint, y: bigint): boolean => y - x === 1n;

export function shift(xs: readonly bigint[]): readonly bigint[] {
    return xs.map(inc);
}

function shift_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length && xs.every((x, i) => result[i] - x === 1n);
}

const magnitude = (x: bigint): bigint => x < 0n ? -x : x;
const magnitude_ensures = (x: bigint, result: bigint): boolean =>
    result >= 0n && (result === x || result === -x);

export function absolute(xs: readonly bigint[]): readonly bigint[] {
    return xs.map(magnitude);
}

function absolute_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length &&
        xs.every((x, i) => result[i] >= 0n && (result[i] === x || result[i] === -x));
}
