export function wrongEmpty(xs: readonly bigint[], c: bigint): readonly bigint[] {
    const out = [...xs];
    const old = out.pop() ?? 0n;
    out.push(old + c);
    return out;
}

function wrongEmpty_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const prev = xs.at(-1) ?? 1n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === prev + c : y === xs[i]);
}
