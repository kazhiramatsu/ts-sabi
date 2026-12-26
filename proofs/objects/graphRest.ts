export function extract(x: bigint): bigint {
    const source = { a: x, child: { n: x + 1n }, spare: { n: 2n * x }, extra: 3n };
    const { a, child: old, ...rest } = source;
    rest.spare.n += a;
    old.n -= rest.extra;
    rest.extra += 10n;
    return source.spare.n + source.child.n + source.extra;
}

function extract_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x + 1n;
}
