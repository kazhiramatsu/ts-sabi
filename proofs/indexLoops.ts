// Only the current element is exposed to the accumulator update.
export function total(xs: readonly bigint[]): bigint {
    let amount = 0n;
    for (let i = 0; i < xs.length; i++) {
        amount += xs[i];
    }
    return amount;
}

function total_ensures(xs: readonly bigint[], result: bigint): boolean {
    let expected = 0n;
    for (const item of xs) {
        expected = item + expected;
    }
    return expected === result;
}

export function addAll(initial: bigint, values: readonly bigint[]): bigint {
    let balance = initial;
    for (const value of values) {
        balance = balance + value;
    }
    return balance;
}

function addAll_ensures(initial: bigint, values: readonly bigint[], result: bigint): boolean {
    let expected = initial;
    for (let k = 0; k < values.length; ++k) {
        expected = values[k] + expected;
    }
    return result === expected;
}

type Item = { readonly price: bigint; readonly quantity: bigint };

export function cost(initial: bigint, items: readonly Item[]): bigint {
    let amount = initial;
    for (let row = 0; row < items.length; row += 1) {
        amount += items[row].price * items[row].quantity;
    }
    return amount;
}

function cost_ensures(initial: bigint, items: readonly Item[], result: bigint): boolean {
    let expected = initial;
    for (const item of items) {
        expected = item.quantity * item.price + expected;
    }
    return expected === result;
}

export function size(values: readonly string[]): bigint {
    let n = 0n;
    for (let j = 0; j < values.length; j = j + 1) {
        n += 1n;
    }
    return n;
}

function size_ensures(values: readonly string[], result: bigint): boolean {
    return result === BigInt(values.length);
}

export function all(flags: readonly boolean[]): boolean {
    let ok = true;
    for (let i = 0; i < flags.length; i++) {
        ok &&= flags[i];
    }
    return ok;
}

function all_ensures(flags: readonly boolean[], result: boolean): boolean {
    return result === flags.every(flag => flag);
}

export function deduct(initial: bigint, values: readonly bigint[]): bigint {
    let amount = initial;
    for (let i = 0; i < values.length; i++) {
        amount -= values[i] - 1n;
    }
    return amount;
}

function deduct_ensures(initial: bigint, values: readonly bigint[], result: bigint): boolean {
    let expected = initial;
    for (const value of values) {
        expected = expected + 1n - value;
    }
    return result === expected;
}
