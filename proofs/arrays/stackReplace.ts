export function replaceLast(xs: readonly bigint[], c: bigint): readonly bigint[] {
    const out = [...xs];
    out.pop();
    out.push(c);
    return out;
}

function replaceLast_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === c : y === xs[i]);
}
