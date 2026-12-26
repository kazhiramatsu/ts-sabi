// The step and the initial value are interpreted from the arrow and
// the second argument. The postconditions use independent traversals.
export function sum(xs: readonly bigint[]): bigint {
    return xs.reduce((acc, x) => x + acc, 0n);
}

function sum_ensures(xs: readonly bigint[], result: bigint): boolean {
    let expected = 0n;
    for (const item of xs) {
        expected += item;
    }
    return expected === result;
}

export function maximum(initial: bigint, xs: readonly bigint[]): bigint {
    return xs.reduce((best, x) => x > best ? x : best, initial);
}

function maximum_ensures(initial: bigint, xs: readonly bigint[], result: bigint): boolean {
    return result >= initial && xs.every(x => result >= x) &&
        (result === initial || xs.some(x => result === x));
}

export function all(xs: readonly boolean[]): boolean {
    return xs.reduce((ok, x) => ok && x, true);
}

function all_ensures(xs: readonly boolean[], result: boolean): boolean {
    return result === xs.every(x => x);
}

export function total(scale: bigint, xs: readonly bigint[]): bigint {
    return xs.reduce((acc, x) => acc + x * scale, 0n);
}

function total_ensures(scale: bigint, xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((sumOfProducts, value) => sumOfProducts + scale * value, 0n);
}
