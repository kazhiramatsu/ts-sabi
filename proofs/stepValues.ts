export function savedBefore(x: bigint): bigint {
    let n = x;
    const old: bigint = n++;
    let updated = --n;
    updated++;
    return old + n + updated;
}
function savedBefore_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 1n;
}

export function savedAfter(x: number): number {
    let n = x;
    const next: number = ++n;
    n--;
    return next;
}
function savedAfter_ensures(x: number, result: number): boolean {
    return Object.is(result, x + 1);
}

export function original(x: number): number {
    let n = x;
    return n--;
}
function original_ensures(x: number, result: number): boolean {
    let m = x;
    const old = m++;
    return Object.is(result, old);
}

export function conditionalStep(x: bigint, up: boolean): bigint {
    let n = x;
    if (up) return ++n;
    return n--;
}
function conditionalStep_ensures(x: bigint, up: boolean, result: bigint): boolean {
    return result === (up ? x + 1n : x);
}
