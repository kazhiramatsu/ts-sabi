export const magnitude = (x: number): number => Math.abs(x);

const magnitude_ensures = (x: number, result: number): boolean =>
    Object.is(result, Math.max(x, -x)) && !Object.is(result, -0);

export function sign(x: number): number {
    return Math.sign(x);
}

function sign_ensures(x: number, result: number): boolean {
    if (x < 0) return result === -1;
    if (x > 0) return result === 1;
    return Object.is(result, x);
}

export const smaller = (a: number, b: number): number => Math.min(a, b);
const smaller_ensures = (a: number, b: number, result: number): boolean =>
    Object.is(result, Math.min(b, a));

export function largest(a: number, b: number, c: number): number {
    return Math.max(a, b, c);
}

function largest_ensures(a: number, b: number, c: number, result: number): boolean {
    return Object.is(result, Math.max(a, Math.max(b, c)));
}

export const emptyMax = (): number => Math.max();
const emptyMax_ensures = (result: number): boolean => result < 0 && !Number.isFinite(result);
