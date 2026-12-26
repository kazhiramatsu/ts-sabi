export function balance(x: bigint): bigint {
    let value = x;
    ++value;
    value--;
    --value;
    value++;
    return value;
}
function balance_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}

export function bump(x: number): number {
    let value = x;
    value++;
    return value;
}
function bump_ensures(x: number, result: number): boolean {
    return Object.is(result, x + 1);
}

export function lower(x: number): number {
    let value = x;
    --value;
    return value;
}
function lower_ensures(x: number, result: number): boolean {
    return Object.is(result, x - 1);
}
