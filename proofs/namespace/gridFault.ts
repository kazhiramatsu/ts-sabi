namespace Algebra {
    export function pair(x: bigint): bigint {
        return x * (x - 1n);
    }

    function pair_ensures(x: bigint, out: bigint): boolean {
        return out === x * x - x;
    }
}

export function compare(x: bigint, y: bigint): bigint {
    return Algebra.pair(x) * Algebra.pair(y) * (y - 2n);
}

function compare_ensures(x: bigint, y: bigint, result: bigint): boolean {
    return result === 0n;
}
