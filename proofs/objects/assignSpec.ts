interface Cell {
    x: bigint;
    y: bigint;
}

export function merge(dst: Cell, left: Cell, right: Cell): Cell {
    return Object.assign(dst, left, right, dst);
}

function merge_ensures(dst: Cell, left: Cell, right: Cell, result: Cell): boolean {
    return result === dst && (right === dst
        ? result.x === left.x && result.y === left.y
        : result.x === right.x && result.y === right.y);
}
