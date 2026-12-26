export function behind(x: bigint): bigint {
    let n = x;
    const old = n++;
    return old - n;
}
function behind_ensures(x: bigint, result: bigint): boolean {
    return result === 0n;
}

export function same(x: number): number {
    let n = x;
    const latest = ++n;
    return latest;
}
function same_ensures(x: number, result: number): boolean {
    return Object.is(result, x);
}
