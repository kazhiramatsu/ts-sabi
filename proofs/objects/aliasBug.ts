interface Cell {
    balance: bigint;
}

export function transfer(left: Cell, right: Cell, n: bigint): void {
    left.balance -= n;
    right.balance += n;
}

// This promise is false when left and right are the same object.
function transfer_ensures(
    same: boolean, n: bigint,
    oldLeft: bigint, oldRight: bigint,
    newLeft: bigint, newRight: bigint
): boolean {
    return newLeft === oldLeft - n && newRight === oldRight + n;
}
