namespace Money {
    export function add(x: bigint, y: bigint): bigint {
        return x + y;
    }

    function add_ensures(a: bigint, b: bigint, out: bigint): boolean {
        return out === b + a;
    }
}

export = Money;
