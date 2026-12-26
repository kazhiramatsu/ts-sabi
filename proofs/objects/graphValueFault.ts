export function capture(x: bigint): bigint {
    const graph = { dst: { link: { n: x }, n: 3n }, other: { n: 2n * x } };
    Object.assign(graph.dst, { link: graph.other }, graph.dst.link);
    return graph.dst.n;
}

function capture_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
