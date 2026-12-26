export function misplaced(x: bigint): bigint {
    let i = 0n;
    while (i < x) {
        if (i === 2n) break;
        i += 1n;
    }
    return i;
}

function misplaced_ensures(x: bigint, result: bigint): boolean {
    return x <= 0n ? result === 0n : result === x;
}
