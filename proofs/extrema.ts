export function maximum(initial: bigint, xs: readonly bigint[]): bigint {
    let best = initial;
    for (const x of xs) {
        best = x > best ? x : best;
    }
    return best;
}

function maximum_ensures(initial: bigint, xs: readonly bigint[], result: bigint): boolean {
    return result >= initial && xs.every(x => result >= x) &&
        (result === initial || xs.some(x => result === x));
}

export function minimum(initial: bigint, xs: readonly bigint[]): bigint {
    let best = initial;
    for (const x of xs) {
        best = x < best ? x : best;
    }
    return best;
}

function minimum_ensures(initial: bigint, xs: readonly bigint[], result: bigint): boolean {
    return result <= initial && xs.every(x => result <= x) &&
        (result === initial || xs.some(x => result === x));
}

// Use the actual extrema, not another inspection of the input.
export function width(initial: bigint, xs: readonly bigint[]): bigint {
    return maximum(initial, xs) - minimum(initial, xs);
}

function width_ensures(initial: bigint, xs: readonly bigint[], result: bigint): boolean {
    return result >= 0n && xs.every(x => initial - x <= result && x - initial <= result);
}
