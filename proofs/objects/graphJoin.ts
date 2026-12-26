export function append(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    const copy = rows.concat(rows, { n: x + 1n });
    copy[2].n += copy[4].n;
    copy[1] = copy[0];
    return copy[0] === rows[0] ? rows[0].n + rows[1].n + copy[4].n : 0n;
}

function append_ensures(x: bigint, result: bigint): boolean {
    return result === 5n * x + 2n;
}
