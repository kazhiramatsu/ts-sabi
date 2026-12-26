export function sumLive(x: bigint): bigint {
    const rows = [x, x];
    let total = 0n;
    rows.forEach(v => {
        rows[1] += v;
        total += v;
    });
    return total;
}

function sumLive_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
