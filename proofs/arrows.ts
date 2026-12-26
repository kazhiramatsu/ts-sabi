// No top-level calls. A block-bodied arrow may refer to a later binding.
export const magnitudeOrZero = (x: bigint | null): bigint => {
    if (isAmount(x)) return magnitude(x);
    return 0n;
};

const magnitudeOrZero_ensures = (x: bigint | null, result: bigint): boolean =>
    x === null ? result === 0n : result >= 0n && (result === x || -result === x);

const isAmount = (x: bigint | null): x is bigint => typeof x === "bigint";

const magnitude = (x: bigint): bigint => x >= 0n ? x : -x;

function magnitude_ensures(x: bigint, result: bigint): boolean {
    return result >= x && result >= -x && (result === x || result === -x);
}

type Pair = { readonly min: bigint; readonly max: bigint };

export const ordered = (x: bigint, y: bigint): Pair =>
    x < y ? { min: x, max: y } : { min: y, max: x };

const ordered_ensures = (x: bigint, y: bigint, result: Pair): boolean =>
    result.min <= result.max &&
    ((result.min === x && result.max === y) || (result.min === y && result.max === x));
