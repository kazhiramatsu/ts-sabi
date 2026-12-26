export function pick(x: bigint): bigint {
    const rows = [{ n: x }, { n: x + 1n }, { n: 2n * x }];
    const { list: [first, , last], tag } = { list: rows, tag: x + 3n };
    const current = { ...first, cache: [...rows] };
    current.cache[2].n += tag;
    return first.n + last.n + current.n;
}

function pick_ensures(x: bigint, result: bigint): boolean {
    return result === 5n * x + 3n;
}
