export function overwrite(x: bigint): bigint {
    const a = { row: { n: x } };
    const b = { row: { n: 2n * x } };
    const merged = { ...a, ...b };
    merged.row.n += x;
    return a.row.n;
}

function overwrite_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
