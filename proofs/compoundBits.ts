// Each round updates one accumulator, in source order.
export function mix(seed: bigint, xs: readonly bigint[]): bigint {
    let state = seed;
    for (const x of xs) {
        state ^= x;
        state |= 1n;
        state &= 255n;
        state <<= 2n;
        state >>= 1n;
    }
    return state;
}
function mix_ensures(seed: bigint, xs: readonly bigint[], result: bigint): boolean {
    let acc = seed;
    for (const x of xs) {
        acc = ((acc ^ x | 1n) & 255n) << 2n >> 1n;
    }
    return result === acc;
}

export function unsigned(seed: number, shifts: readonly number[]): number {
    let word = seed;
    for (const shift of shifts) {
        word >>>= shift;
    }
    return word;
}
function unsigned_ensures(seed: number, shifts: readonly number[], result: number): boolean {
    let expected = seed;
    for (const n of shifts) {
        expected = expected >>> n;
    }
    return Object.is(result, expected);
}

export function accumulate(seed: bigint, xs: readonly bigint[]): bigint {
    let state = seed;
    for (const x of xs) {
        state ??= 1n / 0n;
        state **= 2n;
        state += x;
    }
    return state;
}
function accumulate_ensures(seed: bigint, xs: readonly bigint[], result: bigint): boolean {
    let expected = seed;
    for (const x of xs) {
        expected = expected * expected + x;
    }
    return expected === result;
}
