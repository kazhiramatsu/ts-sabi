// Calls start from any prior values of a and b.
let a: bigint = 0n;
let b: bigint = 0n;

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

// A failed right-hand side prevents the write to b. The earlier write remains.
function update_throws(
    x: bigint, oldA: bigint, oldB: bigint, newA: bigint, newB: bigint
): boolean {
    return x === 0n && newA === oldA + 1n && newB === oldB;
}
