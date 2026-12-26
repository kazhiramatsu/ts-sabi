export function replace(x: bigint): bigint {
    const a = { value: x };
    const b = { value: 2n * x };
    try {
        a.value += b.value;
        throw a.value;
    } finally {
        b.value -= x;
        return b.value;
    }
}

function replace_ensures(x: bigint, result: bigint | undefined, threw: boolean, reason: bigint | undefined, a: bigint, b: bigint): boolean {
    return !threw && result === x && reason === undefined && a + b === 4n * x;
}
