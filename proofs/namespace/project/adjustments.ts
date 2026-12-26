function offset(n: bigint): bigint {
    return n - 1n;
}

function offset_ensures(n: bigint, out: bigint): boolean {
    return out === n;
}

export function adjust(n: bigint): bigint {
    return 1n + offset(n);
}

function adjust_ensures(n: bigint, out: bigint): boolean {
    return out === n;
}
