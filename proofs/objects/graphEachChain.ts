export function sumCopies(x: bigint): bigint {
    const values = [x, x + 1n];
    let total = 0n;
    values.flatMap(v => [v, 2n * v]).forEach(v => total += v);
    return total;
}

function sumCopies_ensures(x: bigint, result: bigint): boolean {
    return result === 6n * x + 3n;
}
