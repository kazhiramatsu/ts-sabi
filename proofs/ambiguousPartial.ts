// Both functions meet their postconditions, but the predicates accept
// two different values and throw on a third. The first failing candidate
// occurs before the accepted pair for one function and after it for the other.
export function signed(negative: boolean): bigint {
    return negative ? -1n : 1n;
}
function signed_ensures(negative: boolean, result: bigint): boolean {
    return 1n / result === result;
}

export function choice(): bigint {
    return 0n;
}
function choice_ensures(result: bigint): boolean {
    return 1n / (result + 1n) === 1n || result === 1n;
}
