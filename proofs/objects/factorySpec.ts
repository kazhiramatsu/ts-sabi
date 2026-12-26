interface Cell {
    readonly value: bigint;
    same(other: object): boolean;
    owns(other: object): boolean;
}

export function make(x: bigint): Cell {
    const Box = class Local {
        #value: bigint;
        constructor(v: bigint) { this.#value = v + 1n; }
        get value(): bigint { return this.#value; }
        same(other: object): boolean { return other instanceof Local; }
        owns(other: object): boolean { return #value in other; }
    };
    return new Box(x);
}

function make_ensures(x: bigint, result: Cell, earlier: Cell | undefined): boolean {
    return result.value === x + 1n && result.same(result) && result.owns(result) &&
        (earlier === undefined || (
            !result.same(earlier) && !result.owns(earlier) &&
            !earlier.same(result) && !earlier.owns(result)));
}
