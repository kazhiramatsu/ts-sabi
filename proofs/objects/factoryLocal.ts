interface Cell {
    readonly value: bigint;
    same(other: object): boolean;
    owns(other: object): boolean;
}

export function make(x: bigint): Cell {
    class Local {
        #value: bigint;
        constructor(v: bigint) { this.#value = 2n * v - 3n; }
        get value(): bigint { return this.#value; }
        same(other: object): boolean { return other instanceof Local; }
        owns(other: object): boolean { return #value in other; }
    }
    return new Local(x);
}

function make_ensures(x: bigint, result: Cell, earlier: Cell | undefined): boolean {
    return result.value === x + x - 3n && result.same(result) && result.owns(result) &&
        (earlier === undefined || (
            !result.same(earlier) && !result.owns(earlier) &&
            !earlier.same(result) && !earlier.owns(result)));
}
