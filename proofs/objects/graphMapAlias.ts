export function select(x: bigint): bigint {
    const first = { n: x };
    const second = { n: 2n * x };
    const rows = [first, second, first];
    const selected = rows.map(row => row === first ? second : row);
    selected[0].n += x;
    selected[1] = first;
    return selected[0] === selected[2] ? rows[1].n + selected[1].n : 0n;
}

function select_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x;
}
