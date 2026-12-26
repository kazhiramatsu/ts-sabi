export function overwritten(x: bigint): bigint {
    let state = x;
    state += 1n;
    state *= 2n;
    return state;
}
function overwritten_ensures(x: bigint, result: bigint): boolean {
    return result === x * 2n + 1n;
}

export function discardedUpdate(x: bigint): bigint {
    let state = 1n;
    state /= x;
    state = 0n;
    return state;
}
function discardedUpdate_ensures(x: bigint, result: bigint): boolean {
    return result === 0n;
}

export function contractWrite(x: bigint): bigint {
    return x;
}
function contractWrite_ensures(x: bigint, result: bigint): boolean {
    let n = result;
    n %= x;
    return n === 0n;
}
