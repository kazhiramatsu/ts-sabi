export function settle(x: bigint): bigint {
    const state = { value: x };
    const audit = { value: 0n };
    const sink = {
        get value(): bigint {
            return state.value;
        },
        set value(v: bigint) {
            audit.value = 10n * audit.value + 1n;
            state.value += v;
            throw state.value;
        }
    };
    try {
        try {
            sink.value = x + 1n;
        } finally {
            audit.value = 10n * audit.value + 2n;
        }
    } catch {
        audit.value = 10n * audit.value + 3n;
        return state.value;
    } finally {
        state.value += 4n;
        audit.value = 10n * audit.value + 4n;
    }
    return 0n;
}

function settle_ensures(x: bigint, result: bigint | undefined, threw: boolean, reason: bigint | undefined, audit: bigint, state: bigint): boolean {
    return !threw && result === state - 4n && reason === undefined && state === 2n * x + 5n && audit === 1234n;
}
