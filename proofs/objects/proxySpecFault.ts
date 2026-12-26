interface Cell {
    x: bigint;
    y: bigint;
}

export function adjust(target: Cell, delta: bigint): bigint {
    const view = new Proxy(target, {
        get(t) {
            return t.y;
        },
        set(t, key, value: bigint) {
            t.y = t.y + value;
            return value !== 0n;
        }
    });
    view.x = delta;
    return view.x;
}

function adjust_ensures(
    before: Cell,
    delta: bigint,
    after: Cell,
    result: bigint | undefined,
    frozenX: boolean,
    writableY: boolean,
    calls: string
): boolean {
    return result === undefined ? after.y === before.y : true;
}
