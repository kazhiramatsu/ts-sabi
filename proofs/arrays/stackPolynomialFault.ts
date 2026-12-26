export function hiddenProduct(xs: readonly bigint[], c: bigint): readonly bigint[] {
    const out = [...xs];
    const old = out.pop() ?? 0n;
    out.push(old * (old - 1n) * c * (c - 1n) * (c + 1n) * (c - 2n) * (c + 2n));
    return out;
}

function hiddenProduct_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const prev = xs.at(-1) ?? 0n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === prev - prev : y === xs[i]);
}
