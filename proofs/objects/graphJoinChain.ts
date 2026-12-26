export function flattenTail(x: bigint): bigint {
    const nested = [[x, 2n * x], [3n * x]];
    const result = nested.concat([[4n * x]]).flat().toReversed().slice(1);
    return result[0] + result[1] + result[2];
}

function flattenTail_ensures(x: bigint, result: bigint): boolean {
    return result === 6n * x;
}
