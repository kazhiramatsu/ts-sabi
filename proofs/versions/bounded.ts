export function advance(x: bigint): bigint {
    return x;
}

function advance_ensures(x: bigint, result: bigint): boolean {
    return result >= x && result <= x + 2n;
}

export function isText(x: string | bigint): x is string {
    return typeof x === "string";
}
