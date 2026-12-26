export function save(x: bigint): bigint {
    const a = { n: x };
    const b = { n: 2n * x };
    let cursor = a;
    cursor.n += 3n;
    const box = { current: cursor, nested: [{ row: cursor, saved: cursor.n }] };
    cursor = b;
    box.current.n += cursor.n;
    return box.nested[0].row === a ? box.nested[0].saved + a.n : 0n;
}

function save_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x + 6n;
}
