namespace Store {
    export function use(x: bigint): bigint {
        return Price.twice(x);
    }

    function use_ensures(x: bigint, result: bigint): boolean {
        return result === x + 2n;
    }
}

namespace Store {
    export namespace Price {
        export function twice(x: bigint): bigint {
            return plus(plus(x));
        }

        function twice_ensures(x: bigint, result: bigint): boolean {
            return result === 2n + x;
        }
    }

    export function plus(n: bigint): bigint {
        return n + 1n;
    }

    function plus_ensures(n: bigint, result: bigint): boolean {
        return result === 1n + n;
    }
}

export function main(): bigint {
    return Store.use(40n);
}

function main_ensures(result: bigint): boolean {
    return result === 42n;
}
