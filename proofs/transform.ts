const magnitude = (x: bigint): bigint => x < 0n ? -x : x;
const magnitude_ensures = (x: bigint, result: bigint): boolean =>
    result >= 0n && (result === x || result === -x);

// Match every output position with the input at the same position.
export const distances = (xs: readonly bigint[]): readonly bigint[] => xs.map(magnitude);

function distances_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length &&
        xs.every((x, i) => result[i] >= 0n && (result[i] === x || result[i] === -x));
}

const positive = (x: bigint): boolean => x > 0n;
const positive_ensures = (x: bigint, result: boolean): boolean => result === (x >= 1n);

export function gains(xs: readonly bigint[]): readonly bigint[] {
    return xs.filter(positive);
}

function gains_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length <= xs.length && result.every(x => x > 0n) &&
        xs.every(x => x <= 0n || result.some(y => x === y));
}

export function nonzeroDistances(xs: readonly bigint[]): readonly bigint[] {
    return distances(xs).filter(positive);
}

function nonzeroDistances_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length <= xs.length && result.every(x => x >= 1n);
}
