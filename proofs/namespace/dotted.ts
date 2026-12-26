namespace Billing.Price.Cents {
    export function multiply(x: bigint, y: bigint, z: bigint): bigint {
        return x * (y + z);
    }

    function multiply_ensures(x: bigint, y: bigint, z: bigint, out: bigint): boolean {
        return out === x * y + z * x;
    }
}

export function amount(a: bigint, b: bigint): bigint {
    return Billing.Price.Cents.multiply(a + b, a, -b);
}

function amount_ensures(a: bigint, b: bigint, result: bigint): boolean {
    return result === a * a - b * b;
}
