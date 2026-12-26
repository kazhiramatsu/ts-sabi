export function asInt(x: number): number {
    return ~~x;
}
function asInt_ensures(x: number, result: number): boolean {
    return Object.is(result, x | 0);
}

export function fold(x: number, y: number): number {
    return x ^ y ^ y;
}
function fold_ensures(x: number, y: number, result: number): boolean {
    return Object.is(result, x & x);
}

export function maskedCount(x: number): number {
    return x >>> 32;
}
function maskedCount_ensures(x: number, result: number): boolean {
    return Object.is(result, x >>> 0);
}

export function sign(x: number): number {
    return x >> 0;
}
function sign_ensures(x: number, result: number): boolean {
    return Object.is(result, x << 0);
}
