function flipTwice(x: number): number {
    return -(-x);
}

function flipTwice_ensures(x: number, result: number): boolean {
    return Object.is(x, result);
}

function isNegativeZero(x: number): boolean {
    return Object.is(x, -0);
}

function isNegativeZero_ensures(x: number, result: boolean): boolean {
    return result === (x === 0 && !Object.is(x, 0));
}
