export class Money {
    static add(left: bigint, right: bigint): bigint {
        return left + right;
    }

    static add_ensures(x: bigint, y: bigint, result: bigint): boolean {
        return result === y + x;
    }
}

export namespace Money {
    export function twice(x: bigint): bigint {
        return Money.add(x, x);
    }

    function twice_ensures(n: bigint, result: bigint): boolean {
        return result === 2n * n;
    }
}

export function main(): bigint {
    return Money.twice(21n);
}

function main_ensures(result: bigint): boolean {
    return result === 42n;
}
