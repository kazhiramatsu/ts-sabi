export function swap(x: bigint): bigint {
    let current = { n: x };
    let reserve = { n: x + 1n };
    const old = current;
    current = reserve;
    reserve = old;
    current.n += reserve.n;
    reserve.n -= x;
    return old === reserve ? current.n + reserve.n : 0n;
}

function swap_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x + 1n;
}
