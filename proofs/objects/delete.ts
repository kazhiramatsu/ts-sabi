interface Cell {
    value?: bigint;
}

export function drop(target: Cell): boolean {
    return delete target.value;
}
