// The second argument x must keep its value from the caller even after
// the first formal x receives y. The callee occurs later in the file.
export function reverse(x: bigint, y: bigint): bigint {
    return difference(y, x);
}

function reverse_ensures(a: bigint, b: bigint, result: bigint): boolean {
    return result === b - a;
}

const difference = (x: bigint, y: bigint): bigint => x - y;

function difference_ensures(left: bigint, right: bigint, r: bigint): boolean {
    return r + right === left;
}

function signChange(s: bigint, t: bigint): boolean {
    const d = difference(s, t);
    return d === -reverse(s, t);
}

const signChange_ensures = (s: bigint, t: bigint, r: boolean): boolean => r;

function numberOrZero(x: number, enabled: boolean): number {
    return enabled ? x : 0;
}

function numberOrZero_ensures(x: number, enabled: boolean, r: number): boolean {
    return enabled ? Object.is(r, x) : Object.is(r, 0);
}

export function discardNonfinite(x: number): number {
    return numberOrZero(x, Number.isFinite(x));
}

function discardNonfinite_ensures(x: number, r: number): boolean {
    return Number.isFinite(x) ? Object.is(x, r) : Object.is(0, r);
}
