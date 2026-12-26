export function overlay(x: bigint): bigint {
    const a = { n: x, tag: 1n, child: { n: x } };
    const b = { n: 2n * x, other: x + 1n };
    const combined = { ...a, ...b, n: x + 3n };
    combined.child.n += combined.n;
    return a.child.n + combined.other;
}

function overlay_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 4n;
}
