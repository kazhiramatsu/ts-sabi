export function flatten(x: bigint): bigint {
    const first = { n: x };
    const second = { n: 2n * x };
    const layers = [[[first]], [[second], [first]]];
    const rows = layers.flat(2);
    rows[2].n += rows[1].n;
    return rows[0] === rows[2] ? first.n + second.n : 0n;
}

function flatten_ensures(x: bigint, result: bigint): boolean {
    return result === 5n * x;
}
