// These contracts deliberately confuse search semantics.
function strict(xs: readonly number[], key: number): boolean {
    return xs.includes(key, 0);
}

function strict_ensures(xs: readonly number[], key: number, result: boolean): boolean {
    return result === (xs.indexOf(key, 0) >= 0);
}

function relative(xs: readonly bigint[]): number {
    return xs.indexOf(0n, 1);
}

function relative_ensures(xs: readonly bigint[], result: number): boolean {
    return Object.is(result, xs.slice(1).findIndex(x => x === 0n));
}

function signed(xs: readonly number[]): boolean {
    return xs.includes(-0, -1);
}

function signed_ensures(xs: readonly number[], result: boolean): boolean {
    return result === xs.slice(-1).some(x => Object.is(x, -0));
}

// Both arguments are evaluated even on empty input.
function eager(xs: readonly bigint[]): boolean {
    return xs.includes(1n / 0n, xs.length);
}

function eager_ensures(xs: readonly bigint[], result: boolean): boolean {
    return true;
}

function offset(xs: readonly string[], key: string, starts: readonly number[]): number {
    return xs.indexOf(key, starts[0]);
}

function offset_ensures(xs: readonly string[], key: string, starts: readonly number[], result: number): boolean {
    return true;
}
