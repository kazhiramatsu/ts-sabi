export function endpoints(x: number): boolean {
    return Math.floor(x) <= x && x <= Math.ceil(x);
}

function endpoints_ensures(x: number, result: boolean): boolean {
    return result === !Number.isNaN(x);
}

export const nearest = (x: number): number => Math.round(x);

const nearest_ensures = (x: number, result: number): boolean =>
    Number.isInteger(result) === Number.isFinite(x) &&
    Object.is(Math.trunc(result), result) && Object.is(Math.round(result), result);

// Integer conversion is safe after truncating a finite input. A zero
// sign erased by BigInt is not observable with strict equality.
export function truncate(x: number): bigint {
    return Number.isFinite(x) ? BigInt(Math.trunc(x)) : 0n;
}

function truncate_ensures(x: number, result: bigint): boolean {
    return Number.isFinite(x) ? Number(result) === Math.trunc(x) : result === 0n;
}

export function halve(): number {
    return Math.round(-0.5);
}

function halve_ensures(result: number): boolean {
    return Object.is(result, -0);
}
