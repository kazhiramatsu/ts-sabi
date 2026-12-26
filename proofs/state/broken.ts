// The first write is committed even when the second operand throws.
let a = 0n;
let b = 0n;

export function update(x: bigint): bigint {
    a += 1n;
    b = 1n / x;
    return b;
}

function update_ensures(
    x: bigint, oldA: bigint, oldB: bigint, result: bigint, newA: bigint, newB: bigint
): boolean {
    return x !== 0n && newA === oldA + 1n && newB === 1n / x && result === newB;
}

// Deliberately wrong. This would require rolling back the write to a.
function update_throws(
    x: bigint, oldA: bigint, oldB: bigint, newA: bigint, newB: bigint
): boolean {
    return x === 0n && newA === oldA && newB === oldB;
}
