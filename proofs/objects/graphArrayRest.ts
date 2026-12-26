export function split(x: bigint): bigint {
    const rows = [{ n: x }, { n: x + 10n }, { n: 2n * x }, { n: 1n }];
    const [first, , ...tail] = rows;
    tail[0].n += first.n;
    tail[1] = first;
    tail[1].n += 2n;
    return rows[3] !== tail[1] ? rows[2].n + rows[0].n + rows[3].n : 0n;
}

function split_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x + 3n;
}
