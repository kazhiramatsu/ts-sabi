// Each postcondition is also an invariant over the processed prefix.
export function addDistances(start: bigint, deltas: readonly bigint[]): bigint {
    let total = start;
    for (const delta of deltas) {
        total = total + (delta < 0n ? -delta : delta);
    }
    return total;
}

function addDistances_ensures(start: bigint, deltas: readonly bigint[], result: bigint): boolean {
    return deltas.length === 0 ? result === start : result >= start;
}

type Update =
    | { readonly kind: "raise"; readonly amount: bigint }
    | { readonly kind: "hold" };

export function highWaterMark(initial: bigint, events: readonly Update[]): bigint {
    let highest = initial;
    for (const event of events) {
        highest = event.kind === "raise" && event.amount > highest ? event.amount : highest;
    }
    return highest;
}

function highWaterMark_ensures(initial: bigint, events: readonly Update[], result: bigint): boolean {
    return result >= initial && (events.length !== 0 || result === initial);
}

// Establish a closed form for the accumulator, including the empty input.
export function countFrom(initial: bigint, xs: readonly bigint[]): bigint {
    let count = initial;
    for (const item of xs) {
        count = count + 1n;
    }
    return count;
}

function countFrom_ensures(initial: bigint, xs: readonly bigint[], result: bigint): boolean {
    return result === initial + BigInt(xs.length);
}
