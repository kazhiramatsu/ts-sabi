export function transfer(x: bigint): bigint {
    const pair = { left: { balance: x, fee: 1n }, right: { balance: 2n * x, fee: 3n } };
    const old = pair.left;
    pair.left = pair.right;
    pair.left.balance += old.fee;
    old.balance -= pair.right.fee;
    return pair.left === pair.right ? pair.right.balance + old.balance : 0n;
}

function transfer_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x - 2n && result < 3n * x;
}
