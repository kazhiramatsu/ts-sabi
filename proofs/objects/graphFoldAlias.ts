export function selectRef(x: bigint): bigint {
    const first = { n: x };
    const second = { n: 2n * x };
    const rows = [first, second, first];
    const selected = rows.reduce((acc, row) => acc === first ? row : acc);
    selected.n += x;
    return selected === second ? second.n + first.n : 0n;
}

function selectRef_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x;
}
