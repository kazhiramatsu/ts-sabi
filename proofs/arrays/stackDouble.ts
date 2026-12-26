export function doubleLast(xs: readonly bigint[]): readonly bigint[] {
    const out = [...xs];
    const old = out.pop() ?? -1n;
    out.push(old * 2n);
    return out;
}

function doubleLast_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const prev = xs.at(-1) ?? -1n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === prev + prev : y === xs[i]);
}
