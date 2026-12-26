interface Cell {
    x: bigint;
    y: bigint;
}

export function copy(dst: Cell, src: Cell): Cell {
    return Object.assign(dst, src);
}
