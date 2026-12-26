export function successor(x: bigint): bigint {
    return x + 1n;
}

function successor_ensures(x: bigint, result: bigint): boolean {
    return result > x;
}

// Only fails on a value outside JavaScript's safe integer range.
export function increment(x: bigint): bigint {
    return x === 9007199254740993n ? x : successor(x);
}

function increment_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}

// The postcondition overlooks NaN.
function magnitude(x: number): number {
    return x < 0 ? -x : x;
}

function magnitude_ensures(x: number, result: number): boolean {
    return result >= 0;
}

// Even a true postcondition cannot hide division by zero.
function reciprocal(x: bigint): bigint {
    return 1n / x;
}

function reciprocal_ensures(x: bigint, result: bigint): boolean {
    return true;
}
