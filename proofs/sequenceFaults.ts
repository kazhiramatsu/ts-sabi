export function discarded(x: bigint): undefined {
    return void (1n / x);
}
function discarded_ensures(x: bigint, result: undefined): boolean {
    return result === undefined;
}

export function statement(x: bigint): bigint {
    2n / x;
    return x;
}
function statement_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}

export function precedence(x: bigint): bigint {
    return void x, x === 0n ? 1n : x;
}
function precedence_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
