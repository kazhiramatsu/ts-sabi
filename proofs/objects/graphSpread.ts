export function clone(x: bigint): bigint {
    const base = { n: x, part: { n: x + 3n } };
    base.n += 2n;
    const copy = { ...base };
    copy.n += 7n;
    copy.part.n += copy.n;
    return copy !== base ? base.n + base.part.n : 0n;
}

function clone_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 14n;
}
