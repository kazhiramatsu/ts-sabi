namespace Rates {
    export class Discount {
        static applyTo(n: bigint): bigint {
            return n - 1n;
        }

        static applyTo_ensures(n: bigint, result: bigint): boolean {
            return result === n - 2n;
        }
    }

    export namespace Discount {
        export function rounded(n: bigint): bigint {
            return Discount.applyTo(n) + 1n;
        }

        function rounded_ensures(n: bigint, result: bigint): boolean {
            return result === n;
        }
    }
}

export function main(): bigint {
    return Rates.Discount.rounded(42n);
}

function main_ensures(result: bigint): boolean {
    return result === 42n;
}
