export function collectItems(x: bigint): bigint {
    const first = { n: x };
    const second = { n: x + 1n };
    const groups = [{ items: [first, second] }, { items: [] }, { items: [first] }];
    const rows = groups.flatMap(group => group.items);
    rows[2].n += rows[1].n;
    return rows[0] === rows[2] ? first.n + second.n : 0n;
}

function collectItems_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 2n;
}
