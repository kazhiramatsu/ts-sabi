// A new helper and a different return value for every input.
function increment(x: bigint): bigint {
    return 1n + x;
}

function increment_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}

export function isText(x: bigint | string): x is string {
    return typeof x !== "bigint";
}

export function advance(x: bigint): bigint {
    return increment(x);
}

function advance_ensures(x: bigint, result: bigint): boolean {
    return result - x === 1n;
}
