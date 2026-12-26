interface Cell {
    x: bigint;
    y: bigint;
}

export function merge(dst: Cell, left: Cell, right: Cell): Cell {
    return Object.assign(dst, left, right, dst);
}

function merge_ensures(dst: Cell, left: Cell, right: Cell, result: Cell): boolean {
    return result === dst && (right === dst
        ? (left === dst ? result.y === left.y : result.y === left.x)
        : result.y === right.y);
}
