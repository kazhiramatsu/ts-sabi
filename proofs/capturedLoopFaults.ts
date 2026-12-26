// The full array, parameters and accumulator have distinct bindings.
export function repeated(xs: readonly bigint[]): bigint {
    let sum = 0n;
    for (let i = 0; i < xs.length; i++) {
        sum += xs[0];
    }
    return sum;
}

function repeated_ensures(xs: readonly bigint[], result: bigint): boolean {
    let total = 0n;
    for (const x of xs) {
        total += x;
    }
    return result === total;
}

export function reset(initial: bigint, values: readonly bigint[]): bigint {
    let total = initial;
    for (const item of values) {
        total = initial + item;
    }
    return total;
}

function reset_ensures(initial: bigint, values: readonly bigint[], result: bigint): boolean {
    return result === values.reduce((sum, x) => sum + x, initial);
}

// An empty input still evaluates the initial value.
export function prepare(xs: readonly bigint[], ratio: bigint): bigint {
    let sum = 1n / ratio;
    for (const x of xs) {
        sum += x;
    }
    return sum;
}

function prepare_ensures(xs: readonly bigint[], ratio: bigint, result: bigint): boolean {
    return true;
}

export function scaleAll(factor: bigint, values: readonly bigint[]): bigint {
    let scaled = 0n;
    for (let i = 0; i < values.length; i++) {
        scaled += values[i] / factor;
    }
    return scaled;
}

function scaleAll_ensures(factor: bigint, values: readonly bigint[], result: bigint): boolean {
    return true;
}
