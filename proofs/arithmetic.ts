export function cancel(x: number): number {
    return x - x;
}

function cancel_ensures(x: number, result: number): boolean {
    return Number.isFinite(x) ? result === 0 : Number.isNaN(result);
}

export function addZero(x: number): number {
    return x + 0;
}

function addZero_ensures(x: number, result: number): boolean {
    return Number.isNaN(x) ? Number.isNaN(result) : result === x;
}

export function plus(x: number, y: number): number {
    return x + y;
}

function plus_ensures(x: number, y: number, result: number): boolean {
    if (Number.isNaN(x) || Number.isNaN(y)) return Number.isNaN(result);
    if (!Number.isFinite(x) || !Number.isFinite(y)) return true;
    return y >= 0 ? result >= x : result <= x;
}

export function square(x: number): number {
    return x * x;
}

function square_ensures(x: number, result: number): boolean {
    return Number.isNaN(x) ? Number.isNaN(result) : result >= 0;
}

export function timesOne(x: number): number {
    return 1 * x;
}

function timesOne_ensures(x: number, result: number): boolean {
    return Number.isNaN(x) ? Number.isNaN(result) : result === x;
}
