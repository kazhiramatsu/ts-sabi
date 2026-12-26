let count: bigint = -2n;

export function read(): bigint {
    return count;
}

function read_ensures(before: bigint, value: bigint, after: bigint): boolean {
    return value === before && before === after;
}

export function add(delta: bigint): bigint {
    const previous = count;
    count += delta;
    return previous;
}

function add_ensures(delta: bigint, before: bigint, value: bigint, after: bigint): boolean {
    return value === before && after === before + delta;
}

export function reset(): bigint {
    count = 0n;
    return count;
}

function reset_ensures(before: bigint, value: bigint, after: bigint): boolean {
    return value === 0n && after === 0n;
}
