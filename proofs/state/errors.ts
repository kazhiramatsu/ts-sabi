// No _throws means that every call must return normally.
let count: bigint = 0n;

export function divide(x: bigint): bigint {
    count += 1n;
    return 7n / x;
}

function divide_ensures(x: bigint, before: bigint, answer: bigint, after: bigint): boolean {
    return after === before + 1n && answer === 7n / x;
}

// A specification that throws instead of returning true also fails.
function observe(): bigint {
    return count;
}

function observe_ensures(before: bigint, answer: bigint, after: bigint): boolean {
    return before === after && 1n / answer === 1n / before;
}

// The initial module value alone would mask this error.
function erase(): bigint {
    count = 0n;
    return count;
}

function erase_ensures(before: bigint, answer: bigint, after: bigint): boolean {
    return after === before && answer === after;
}
