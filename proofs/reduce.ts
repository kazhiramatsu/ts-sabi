const larger = (a: bigint, b: bigint): bigint => a >= b ? a : b;
const larger_ensures = (a: bigint, b: bigint, r: bigint): boolean =>
    r >= a && r >= b && (r === a || r === b);

export const maximum = (initial: bigint, xs: readonly bigint[]): bigint =>
    xs.reduce(larger, initial);

const maximum_ensures = (initial: bigint, xs: readonly bigint[], result: bigint): boolean =>
    result >= initial && xs.every(x => result >= x) &&
    (result === initial || xs.some(x => x === result));

function debit(balance: bigint, charge: bigint): bigint {
    return balance - charge;
}

function debit_ensures(balance: bigint, charge: bigint, result: bigint): boolean {
    return result + charge === balance;
}

export function balance(initial: bigint, charges: readonly bigint[]): bigint {
    return charges.reduce(debit, initial);
}

function balance_ensures(initial: bigint, charges: readonly bigint[], result: bigint): boolean {
    let expected = initial;
    for (const charge of charges) {
        expected = -charge + expected;
    }
    return expected === result;
}
