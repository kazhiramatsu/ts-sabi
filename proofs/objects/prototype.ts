interface Cell {
    value?: bigint;
}

export function adopt(item: Cell, parent: Cell | null): bigint | undefined {
    Object.setPrototypeOf(item, parent);
    return item.value;
}

export function attempt(item: Cell, parent: Cell | null): boolean {
    return Reflect.setPrototypeOf(item, parent);
}
