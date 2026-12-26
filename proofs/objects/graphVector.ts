export function replace(x: bigint): bigint {
    const a = [x, x + 1n, 2n * x];
    const b = [2n * x, x - 1n];
    const holder = { rows: [a, b] };
    Object.assign(holder.rows[0], b);
    a[2] += holder.rows[0][1];
    b[1] = 5n;
    return a[0] + a[1] + a[2];
}

function replace_ensures(x: bigint, result: bigint): boolean {
    return result === 6n * x - 2n;
}
