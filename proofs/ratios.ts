export function selfRatio(x: number): number {
    return x / x;
}

function selfRatio_ensures(x: number, result: number): boolean {
    return x === 0 || !Number.isFinite(x) ? Number.isNaN(result) : result === 1;
}

export function selfRemainder(x: number): number {
    return x % x;
}

function selfRemainder_ensures(x: number, result: number): boolean {
    if (x === 0 || !Number.isFinite(x)) return Number.isNaN(result);
    return x < 0 ? Object.is(result, -0) : Object.is(result, 0);
}

export function remainderByZero(x: number): number {
    return x % 0;
}

function remainderByZero_ensures(x: number, result: number): boolean {
    return Number.isNaN(result);
}

// Number division by zero returns a Number value on every path.
export function divideByZero(x: number): number {
    return x / 0;
}

function divideByZero_ensures(x: number, result: number): boolean {
    if (Number.isNaN(x) || x === 0) return Number.isNaN(result);
    return !Number.isFinite(result) && (x < 0 ? result < 0 : result > 0);
}
