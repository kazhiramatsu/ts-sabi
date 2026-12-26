interface Cell {
    value?: bigint;
}

export function define(target: Cell, value: bigint): Cell {
    return Object.defineProperty(target, "value", {
        value,
        writable: false,
        enumerable: true,
        configurable: false
    });
}
