// A permissive check accepts more than one result.
export function loose(x: bigint): bigint {
    return x;
}

function loose_ensures(x: bigint, value: bigint): boolean {
    return true;
}

// This implementation always returns an acceptable answer. The candidate
// value zero makes the checker throw, even though the body never returns zero.
export function one(): bigint {
    return 1n;
}

function one_ensures(value: bigint): boolean {
    return 1n / value === 1n && value === 1n;
}
