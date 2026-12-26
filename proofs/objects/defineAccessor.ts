interface Cell {
    value?: bigint;
}

export function accessor(
    target: Cell,
    read: (this: Cell) => bigint,
    write: (this: Cell, next: bigint) => void
): boolean {
    return Reflect.defineProperty(target, "value", {
        get: read,
        set: write,
        enumerable: false,
        configurable: true
    });
}
