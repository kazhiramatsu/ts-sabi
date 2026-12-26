export function consume(x: bigint): bigint | undefined {
    const state = { value: x };
    const source = {
        get value(): bigint {
            state.value += 1n;
            throw x;
        }
    };
    try {
        source.value;
        return x;
    } catch {
        state.value += 2n;
    }
}

function consume_ensures(x: bigint, result: bigint | undefined, threw: boolean, reason: bigint | undefined, state: bigint): boolean {
    return !threw && result === undefined && reason === undefined && state === x + 3n;
}
