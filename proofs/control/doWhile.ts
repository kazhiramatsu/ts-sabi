export function atLeastOne(x: bigint): bigint {
    let i = x;
    do {
        ++i;
    } while (i < 1n);
    return i;
}

function atLeastOne_ensures(x: bigint, result: bigint): boolean {
    return x < 0n ? result === 1n : result === x + 1n;
}

function atLeastOne_invariant(x: bigint, i: bigint): boolean {
    return x < 0n ? i <= 1n : i === x + 1n;
}
