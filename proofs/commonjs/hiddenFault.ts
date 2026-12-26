namespace Ledger {
    function hidden(a: bigint, b: bigint): bigint {
        return a * b - b;
    }

    function hidden_ensures(x: bigint, y: bigint, result: bigint): boolean {
        return result === x * y;
    }

    export function sum(x: bigint): bigint {
        return x + hidden(x, 0n) + 2n;
    }

    function sum_ensures(a: bigint, result: bigint): boolean {
        return result === a + 2n;
    }

    export function main(): bigint {
        return sum(40n);
    }

    function main_ensures(result: bigint): boolean {
        return result === 42n;
    }
}

export = Ledger;
