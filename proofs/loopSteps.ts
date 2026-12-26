// old must be a snapshot, even after two writes to balance.
export function adjust(initial: bigint, deltas: readonly bigint[]): bigint {
    let balance = initial;
    for (let i = 0; i < deltas.length; ++i) {
        const old: bigint = balance;
        balance += deltas[i];
        balance *= 2n;
        balance -= old;
    }
    return balance;
}

function adjust_ensures(initial: bigint, deltas: readonly bigint[], result: bigint): boolean {
    let expected = initial;
    for (const delta of deltas) {
        expected += 2n * delta;
    }
    return result === expected;
}

export function divisions(start: bigint, xs: readonly bigint[]): bigint {
    let q = start;
    for (let i = 0; i < xs.length; i++) {
        const x = xs[i];
        if (x === 0n) continue;
        const offset = q % x;
        q -= offset;
        q /= x;
    }
    return q;
}

function divisions_ensures(start: bigint, xs: readonly bigint[], result: bigint): boolean {
    let expected = start;
    for (const x of xs) {
        if (x !== 0n) expected = (expected - expected % x) / x;
    }
    return expected === result;
}

// Both assignments short-circuit. The second division is never run at zero.
export function detected(values: readonly bigint[]): boolean {
    let found = false;
    for (const x of values) {
        found ||= x === 0n;
        found ||= 1n / x > 0n;
    }
    return found;
}

function detected_ensures(values: readonly bigint[], result: boolean): boolean {
    return result === values.some(x => x === 0n || 1n / x > 0n);
}

export function digit(initial: bigint, values: readonly bigint[]): bigint {
    let n = initial;
    for (const x of values) {
        n *= 10n;
        n += x;
        n %= 97n;
    }
    return n;
}

function digit_ensures(initial: bigint, values: readonly bigint[], result: bigint): boolean {
    let expected = initial;
    for (const x of values) {
        expected = (expected * 10n + x) % 97n;
    }
    return result === expected;
}
