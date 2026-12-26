// Immutable arguments may be used in the initializer, the step and the
// return expression. The specifications use independent traversals.
export function weighted(scale: bigint, xs: readonly bigint[], offset: bigint): bigint {
    let sum = offset;
    for (const x of xs) {
        sum += x * scale;
    }
    return sum;
}

function weighted_ensures(scale: bigint, xs: readonly bigint[], offset: bigint, result: bigint): boolean {
    return result === xs.reduce((a, x) => scale * x + a, offset);
}

export function countAbove(xs: readonly bigint[], threshold: bigint): bigint {
    let count = 0n;
    for (let i = 0; i < xs.length; ++i) {
        if (xs[i] <= threshold) continue;
        count += 1n;
    }
    return count;
}

function countAbove_ensures(xs: readonly bigint[], threshold: bigint, result: bigint): boolean {
    return result === BigInt(xs.filter(x => x > threshold).length);
}

export function portions(budget: bigint, values: readonly bigint[]): bigint {
    let sum = 0n;
    for (const x of values) {
        if (x === 0n) continue;
        sum += budget / x;
    }
    return budget - sum;
}

function portions_ensures(budget: bigint, values: readonly bigint[], result: bigint): boolean {
    let left = budget;
    for (let i = 0; i < values.length; i++) {
        const divisor = values[i];
        if (divisor !== 0n) left -= budget / divisor;
    }
    return result === left;
}

export function allBelow(limit: bigint, xs: readonly bigint[]): boolean {
    let ok = true;
    for (let j = 0; j < xs.length; j++) {
        ok &&= xs[j] < limit;
    }
    return ok;
}

function allBelow_ensures(limit: bigint, xs: readonly bigint[], result: boolean): boolean {
    return result === xs.every(x => x < limit);
}

export function contains(xs: readonly string[], needle: string): boolean {
    let found = false;
    for (const word of xs) {
        found ||= needle === word;
    }
    return found;
}

function contains_ensures(xs: readonly string[], needle: string, result: boolean): boolean {
    return result === xs.some(x => x === needle);
}


export function equalToFirst(xs: readonly bigint[]): bigint {
    let count = 0n;
    for (const x of xs) {
        if (x === xs[0]) count += 1n;
    }
    return count;
}

function equalToFirst_ensures(xs: readonly bigint[], result: bigint): boolean {
    if (xs.length === 0) return result === 0n;
    return result === BigInt(xs.filter(x => x === xs[0]).length);
}
