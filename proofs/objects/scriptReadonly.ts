export function blocked(x: bigint): bigint | undefined {
    const state = { value: x };
    const audit = { value: 0n };
    const source = {
        get value(): bigint {
            audit.value += 1n;
            state.value -= 7n;
            return state.value;
        }
    };
    const target = {
        get value(): bigint {
            audit.value += 2n;
            return x;
        }
    };
    Object.assign(target, source);
    audit.value += 4n;
    return x;
}

function blocked_ensures(x: bigint, result: bigint | undefined, threw: boolean, reason: bigint | undefined, state: bigint, audit: bigint): boolean {
    return threw && reason === undefined && result === undefined && state === x - 7n && audit === 1n;
}
