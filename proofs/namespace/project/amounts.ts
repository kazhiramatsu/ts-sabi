export namespace Money {
    export function add(a: bigint, b: bigint): bigint {
        return a + b;
    }

    function add_ensures(a: bigint, b: bigint, r: bigint): boolean {
        return r === b + a;
    }
}

export namespace Money {
    export function twice(x: bigint): bigint {
        return add(x, x);
    }

    function twice_ensures(x: bigint, r: bigint): boolean {
        return r === 2n * x;
    }
}

export function fee(x: bigint): bigint {
    return x + 2n;
}

function fee_ensures(x: bigint, r: bigint): boolean {
    return r === 2n + x;
}
