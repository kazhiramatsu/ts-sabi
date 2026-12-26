export function inverse(x: bigint): bigint {
    return ~~x;
}
function inverse_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}

export function select(x: bigint, mask: bigint): bigint {
    return x & mask | x & ~mask;
}
function select_ensures(x: bigint, mask: bigint, result: bigint): boolean {
    return result === x;
}

export function cancel(x: bigint, key: bigint): bigint {
    return x ^ key ^ key;
}
function cancel_ensures(x: bigint, key: bigint, result: bigint): boolean {
    return result === x;
}

export function shiftBack(x: bigint): bigint {
    return x << 1n >> 1n;
}
function shiftBack_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}

export function shift(x: bigint, n: bigint): bigint {
    return x >> -n;
}
function shift_ensures(x: bigint, n: bigint, result: bigint): boolean {
    return result === x << n;
}

export function square(x: bigint): bigint {
    return x ** 2n;
}
function square_ensures(x: bigint, result: bigint): boolean {
    return result === x * x;
}

export function exponentOrder(): bigint {
    return 2n ** 3n ** 2n;
}
function exponentOrder_ensures(result: bigint): boolean {
    return result === 512n;
}
