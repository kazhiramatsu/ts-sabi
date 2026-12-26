namespace Money {
    export function add(left: bigint, right: bigint): bigint {
        return left + right;
    }

    function add_ensures(a: bigint, b: bigint, out: bigint): boolean {
        return out === b + a;
    }

    export function main(): bigint {
        return add(20n, 22n);
    }

    function main_ensures(out: bigint): boolean {
        return out === 42n;
    }
}

export = Money;
