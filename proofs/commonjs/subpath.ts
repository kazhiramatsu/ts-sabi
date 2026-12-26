namespace Billing.Price.Cents {
    export function multiply(x: bigint, y: bigint, z: bigint): bigint {
        return x * (y + z);
    }

    function multiply_ensures(x: bigint, y: bigint, z: bigint, out: bigint): boolean {
        return out === x * y + z * x;
    }
}

export = Billing.Price;
