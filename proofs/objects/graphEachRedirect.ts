export function redirect(x: bigint): bigint {
    const original = [x, 2n * x, 3n * x];
    const other = [5n * x];
    let rows = original;
    let total = 0n;
    rows.forEach(v => {
        rows = other;
        total += v;
        rows[0] += x;
    });
    return total + rows[0] + original[0];
}

function redirect_ensures(x: bigint, result: bigint): boolean {
    return result === 15n * x;
}
