export function update(x: bigint): bigint {
    const graph = { dst: { link: { n: x }, n: 0n }, other: { n: 2n * x } };
    const saved = graph.dst.link;
    const out = Object.assign(graph.dst, { link: graph.other }, saved);
    out.n += out.link.n;
    return out === graph.dst ? graph.dst.n : 0n;
}

function update_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x;
}
