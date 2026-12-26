export function allInside(xs: readonly bigint[], bound: bigint): boolean {
    return xs.findLast(x => x < -bound || x > bound) === undefined;
}

function allInside_ensures(xs: readonly bigint[], b: bigint, result: boolean): boolean {
    return result === xs.every(y => -b <= y && y <= b);
}
