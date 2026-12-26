export function partial(x: bigint): bigint {
    const first = { value: x + 5n };
    const balance = { value: 1n };
    const audit = { value: 0n };
    const bad = {
        get value(): bigint {
            audit.value = 10n * audit.value + 7n;
            throw balance.value - x;
        }
    };
    const sink = {
        get value(): bigint {
            return balance.value;
        },
        set value(v: bigint) {
            audit.value = 10n * audit.value + 8n;
            balance.value = 2n * v;
        }
    };
    try {
        Object.assign(sink, first, bad, first);
    } finally {
        audit.value = 10n * audit.value + 9n;
        balance.value -= 2n;
    }
    return 0n;
}

function partial_ensures(x: bigint, result: bigint | undefined, threw: boolean, reason: bigint | undefined, audit: bigint, balance: bigint): boolean {
    return threw && result === undefined && reason === x + 10n && balance === 2n * x + 8n && audit === 879n;
}
