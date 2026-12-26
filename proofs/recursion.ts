// The postcondition is a closed form. No summation occurs in the contract.
export function triangular(n: bigint): bigint {
    if (n <= 0n) return 0n;
    return n + triangular(n - 1n);
}

function triangular_ensures(n: bigint, result: bigint): boolean {
    return n <= 0n ? result === 0n : 2n * result === n * (n + 1n);
}

export function sumOfOdds(n: bigint): bigint {
    if (n <= 0n) return 0n;
    return sumOfOdds(n - 1n) + (2n * n - 1n);
}

function sumOfOdds_ensures(n: bigint, result: bigint): boolean {
    return result === (n <= 0n ? 0n : n * n);
}

// This proof must use the contracts of both recursive functions.
export function agrees(n: bigint): boolean {
    if (n <= 0n) return sumOfOdds(n) === triangular(n);
    return sumOfOdds(n) + n === 2n * triangular(n);
}

function agrees_ensures(n: bigint, result: boolean): boolean {
    return result;
}

// The source check must cover both call sites even though the graph
// needs only one self-edge. The two branches use the same smaller input.
export const magnitudeOfCount = (n: bigint): bigint => {
    if (n <= 0n) {
        return -n;
    }
    return n % 2n === 0n
        ? magnitudeOfCount(n - 1n) + 1n
        : 1n + magnitudeOfCount(n - 1n);
};

function magnitudeOfCount_ensures(n: bigint, r: bigint): boolean {
    return r === (n < 0n ? -n : n);
}
