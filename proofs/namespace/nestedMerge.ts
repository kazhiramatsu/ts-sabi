export namespace Shop {
    export namespace Money {
        export function add(left: bigint, right: bigint): bigint {
            return left + right;
        }

        function add_ensures(x: bigint, y: bigint, result: bigint): boolean {
            return result === y + x;
        }
    }
}

export namespace Shop {
    export namespace Money {
        export function twice(x: bigint): bigint {
            return add(x, x);
        }

        function twice_ensures(n: bigint, result: bigint): boolean {
            return result === 2n * n;
        }
    }
}

export function main(): bigint {
    return Shop.Money.twice(21n);
}

function main_ensures(result: bigint): boolean {
    return result === 42n;
}
