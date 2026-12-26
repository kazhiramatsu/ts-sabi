export function merge(x: bigint): bigint {
    const first = { n: x, link: { n: 2n * x } };
    const later = { tag: 5n, n: x + 1n };
    const out = Object.assign({}, first, later, { extra: first.n });
    out.n += 5n;
    out.link.n += out.extra;
    return out !== first ? first.n + first.link.n + out.n + out.tag : 0n;
}

function merge_ensures(x: bigint, result: bigint): boolean {
    return result === 5n * x + 11n;
}
