export function prices(x: bigint): bigint {
    let offset = x;
    const values = [x, 2n * x, 3n * x];
    offset += 1n;
    const totals = values.map((item: bigint): bigint => 2n * item + offset);
    offset += x;
    return totals[0] + totals[1] + totals[2];
}

function prices_ensures(x: bigint, result: bigint): boolean {
    return result === 15n * x + 3n;
}
