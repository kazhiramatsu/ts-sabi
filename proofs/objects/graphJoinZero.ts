export function copyOuter(x: bigint): bigint {
    const groups = [[x, 2n * x], [3n * x]];
    const copy = groups.flat(0);
    copy[0][0] += x;
    copy[1] = copy[0];
    return groups[0][0] + groups[1][0];
}

function copyOuter_ensures(x: bigint, result: bigint): boolean {
    return result === 5n * x;
}
