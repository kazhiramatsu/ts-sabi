export function shift(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    let tail = rows;
    [rows[1], ...tail] = rows;
    tail[0].n += 1n;
    tail[1] = rows[0];
    return tail !== rows ? rows[0].n + rows[2].n : 0n;
}

function shift_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x + 1n;
}
