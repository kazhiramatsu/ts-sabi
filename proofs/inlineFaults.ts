// Materializing the mapped or filtered array visits all elements,
// even when the consumer would have stopped at the first one.
function eagerMap(xs: readonly bigint[]): boolean {
    return xs.map(x => 1n / x).some(x => x === 1n);
}

function eagerMap_ensures(xs: readonly bigint[], result: boolean): boolean {
    return true;
}

function eagerFilter(xs: readonly bigint[]): boolean {
    return xs.filter(x => 1n % x === 0n).length > 0;
}

function eagerFilter_ensures(xs: readonly bigint[], result: boolean): boolean {
    return true;
}

function check(xs: readonly bigint[]): boolean {
    return true;
}

function check_ensures(xs: readonly bigint[], result: boolean): boolean {
    const unused = xs.map(x => 1n / x);
    return result;
}

function wrongSign(delta: bigint, xs: readonly bigint[]): readonly bigint[] {
    return xs.map(x => x - delta);
}

function wrongSign_ensures(delta: bigint, xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length && xs.every((x, i) => result[i] === x + delta);
}
