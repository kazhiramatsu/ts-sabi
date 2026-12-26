export function exchange(x: bigint, y: bigint): bigint {
    let left: bigint = x;
    let right = y;
    const saved = left;
    left = right;
    right = saved;
    left -= right - 1n;
    return left;
}
function exchange_ensures(x: bigint, y: bigint, result: bigint): boolean {
    return result + x === y + 1n;
}

export function adjust(x: bigint, flag: boolean): bigint {
    let n = x;
    n += 2n;
    if (flag) {
        n *= 3n;
        return n;
    }
    n -= 4n;
    return n;
}
function adjust_ensures(x: bigint, flag: boolean, result: bigint): boolean {
    return flag ? result === 3n * x + 6n : result === x - 2n;
}

export function checked(x: bigint): boolean {
    let active = x !== 0n;
    active &&= x / x === 1n;
    return active;
}
function checked_ensures(x: bigint, result: boolean): boolean {
    return result === (x !== 0n);
}

export function negateTwice(x: boolean): boolean {
    let value = x;
    value = !value;
    value = !value;
    return value;
}
function negateTwice_ensures(x: boolean, result: boolean): boolean {
    let copy = result;
    copy = !copy;
    return copy !== x;
}
