// The first failing expression decides the fault, including empty arrays.
function conditionFault(values: readonly bigint[]): bigint {
    for (const x of values) {
        if (1n / x > 0n) return x;
    }
    return 0n;
}

function conditionFault_ensures(values: readonly bigint[], result: bigint): boolean {
    return true;
}

function hitFault(values: readonly bigint[]): bigint {
    for (let j = 0; j < values.length; j++) {
        if (values[j] === 0n) return 1n / values[j];
    }
    return 1n;
}

function hitFault_ensures(values: readonly bigint[], result: bigint): boolean {
    return true;
}

function missFault(values: readonly bigint[]): bigint {
    for (const x of values) {
        if (x >= 0n) return x;
    }
    return values[0];
}

function missFault_ensures(values: readonly bigint[], result: bigint): boolean {
    return true;
}

function oneBased(values: readonly bigint[]): number {
    for (let j = 0; j < values.length; j += 1) {
        if (values[j] === 0n) return j + 1;
    }
    return -1;
}

function oneBased_ensures(values: readonly bigint[], result: number): boolean {
    return Object.is(result, values.findIndex(x => x === 0n));
}
