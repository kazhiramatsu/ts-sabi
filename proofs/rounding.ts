// Float addition can lose a unit even when both inputs are finite.
function increment(x: number): number {
    return x + 1;
}

function increment_ensures(x: number, result: number): boolean {
    return !Number.isFinite(x) || result > x;
}

// Adding a unit can also erase a small nonzero input.
function roundTrip(x: number): number {
    return (x + 1) - 1;
}

function roundTrip_ensures(x: number, result: number): boolean {
    return !Number.isFinite(x) || result === x;
}

// Multiplication can underflow to zero.
function isNonzeroSquare(x: number): boolean {
    return x * x !== 0;
}

function isNonzeroSquare_ensures(x: number, result: boolean): boolean {
    return result === (x !== 0);
}

// Strict equality cannot observe that adding positive zero loses the sign.
function plusZero(x: number): number {
    return x + 0;
}

function plusZero_ensures(x: number, result: number): boolean {
    return Object.is(x, result);
}
