export function stopAtThree(x: bigint): bigint {
    let i = 0n;
    outer: for (; i < x; i++) {
        switch (i) {
            case 0n:
                continue outer;
            default:
                break;
            case 3n:
                break outer;
        }
        i++;
    }
    return i;
}

function stopAtThree_ensures(x: bigint, result: bigint): boolean {
    return x <= 0n ? result === 0n : (x === 1n ? result === 1n : result === 3n);
}

function stopAtThree_invariant(x: bigint, i: bigint): boolean {
    return i === 0n || (i === 1n && x >= 1n) || (i === 3n && x >= 2n);
}
