interface Cell {
    balance: bigint;
}

export function transfer(left: Cell, right: Cell, n: bigint): void {
    left.balance -= n;
    right.balance += n;
}

function transfer_ensures(
    same: boolean, n: bigint,
    oldLeft: bigint, oldRight: bigint,
    newLeft: bigint, newRight: bigint
): boolean {
    return same
        ? newLeft === oldLeft && newRight === oldRight
        : newLeft === oldLeft - n && newRight === oldRight + n;
}
