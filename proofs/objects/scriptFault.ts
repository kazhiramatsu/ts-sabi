export function wrong(x: bigint): bigint {
    const state = { value: x };
    const box = {
        get value(): bigint {
            state.value += x;
            throw state.value;
        }
    };
    return box.value;
}

function wrong_ensures(x: bigint, result: bigint | undefined, threw: boolean, reason: bigint | undefined, state: bigint): boolean {
    return threw && reason === x && result === undefined && state === 2n * x;
}
