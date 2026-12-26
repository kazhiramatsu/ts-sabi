// The module is closed. Both balances may be arbitrary on entry.
let debit = 10n;
let credit = 0n;

export function transfer(amount: bigint): bigint {
    if (amount <= 0n || amount > debit) return 0n;
    debit -= amount;
    credit += amount;
    return amount;
}

function transfer_ensures(
    amount: bigint, oldDebit: bigint, oldCredit: bigint, result: bigint,
    newDebit: bigint, newCredit: bigint
): boolean {
    const accepted = amount > 0n && amount <= oldDebit;
    return result === (accepted ? amount : 0n)
        && newDebit === oldDebit - result
        && newCredit === oldCredit + result
        && newDebit + newCredit === oldDebit + oldCredit;
}
