// A skipped iteration must not execute its division.
export function portions(values: readonly bigint[]): bigint {
    let count = 0n;
    for (let i = 0; i < values.length; i++) {
        if (values[i] === 0n) continue;
        count += 100n / values[i];
    }
    return count;
}

function portions_ensures(values: readonly bigint[], result: bigint): boolean {
    let expected = 0n;
    for (const value of values) {
        if (value !== 0n) {
            expected += 100n / value;
        }
    }
    return result === expected;
}

export function balance(initial: bigint, entries: readonly bigint[]): bigint {
    let total = initial;
    for (const value of entries) {
        if (value < 0n) {
            total -= value;
        } else {
            total += value;
        }
    }
    return total;
}

function balance_ensures(initial: bigint, entries: readonly bigint[], result: bigint): boolean {
    let expected = initial;
    for (let j = 0; j < entries.length; ++j) {
        expected += entries[j] >= 0n ? entries[j] : -entries[j];
    }
    return expected === result;
}

// The postcondition is an invariant. It mentions no loop.
export function high(initial: bigint, xs: readonly bigint[]): bigint {
    let best = initial;
    for (let k = 0; k < xs.length; k++) {
        if (xs[k] > best) best = xs[k];
    }
    return best;
}

function high_ensures(initial: bigint, xs: readonly bigint[], result: bigint): boolean {
    return initial <= result && xs.every(x => x <= result) &&
        (result === initial || xs.some(x => x === result));
}
