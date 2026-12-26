export namespace Billing {
    function discount(x: bigint): bigint {
        return x - 2n;
    }

    function discount_ensures(x: bigint, result: bigint): boolean {
        return result === x + (-2n);
    }

    export namespace US {
        export function fee(x: bigint): bigint {
            return x + 1n;
        }

        function fee_ensures(x: bigint, result: bigint): boolean {
            return result === 1n + x;
        }
    }

    export namespace EU {
        export function fee(x: bigint): bigint {
            return discount(3n * x);
        }

        function fee_ensures(x: bigint, result: bigint): boolean {
            return result === x + x + x - 2n;
        }
    }

    export function total(x: bigint): bigint {
        return US.fee(x) + EU.fee(x);
    }

    function total_ensures(x: bigint, result: bigint): boolean {
        return result === x * 4n - 1n;
    }
}

export function invoice(price: bigint): bigint {
    return Billing.total(price) + Billing.US.fee(price);
}

function invoice_ensures(x: bigint, result: bigint): boolean {
    return result === 5n * x;
}
