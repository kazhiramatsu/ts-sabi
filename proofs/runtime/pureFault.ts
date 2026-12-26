function first(x: bigint, ignored: bigint): bigint {
    return x;
}

function first_ensures(x: bigint, ignored: bigint, result: bigint): boolean {
    return result === x;
}

// A pure function can still throw. The second argument is evaluated
// before first is called, including when x is zero.
export function divide(x: bigint): bigint {
    return first(x, 1n / x);
}

function divide_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
