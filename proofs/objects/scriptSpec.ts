export function sequence(x: bigint): bigint {
    const source = { value: x };
    const ledger = { value: 2n };
    const audit = { value: 0n };
    const box = {
        get value(): bigint {
            audit.value = 10n * audit.value + 1n;
            return ledger.value;
        },
        set value(v: bigint) {
            audit.value = 10n * audit.value + 2n;
            ledger.value = v + 1n;
        }
    };
    const alias = box;
    Object.assign(box, source, alias);
    alias.value += source.value;
    return box.value;
}

function sequence_ensures(x: bigint, result: bigint | undefined, threw: boolean, reason: bigint | undefined, ledger: bigint, audit: bigint): boolean {
    return !threw && reason === undefined && result === ledger && ledger === 2n * x + 3n && audit === 212121n;
}
