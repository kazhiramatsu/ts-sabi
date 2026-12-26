export function visitLive(x: bigint): bigint {
    const rows = [x, 2n * x, 3n * x];
    let total = 0n;
    rows.forEach((v: bigint): void => {
        total += v;
        rows[1] += v;
        rows[2] -= v;
    });
    return total + rows[1] + rows[2];
}

function visitLive_ensures(x: bigint, result: bigint): boolean {
    return result === 8n * x;
}
