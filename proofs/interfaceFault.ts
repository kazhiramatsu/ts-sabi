interface Point {
    readonly x: bigint;
}

interface Pair extends Point {
    readonly y: bigint;
}

export function difference(p: Pair): bigint {
    return p.x - p.x;
}
function difference_ensures(p: Pair, result: bigint): boolean {
    return result + p.y === p.x;
}
