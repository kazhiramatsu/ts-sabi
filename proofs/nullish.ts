type Balance = bigint | null | undefined;

export function balanceOr(value: Balance, fallback: bigint): bigint {
    return value ?? fallback;
}

function balanceOr_ensures(value: Balance, fallback: bigint, result: bigint): boolean {
    if (value === null || value === undefined) return result === fallback;
    return result === value;
}

export function parseBalance(valid: boolean, value: bigint): bigint | undefined {
    return valid ? value : undefined;
}

function parseBalance_ensures(valid: boolean, value: bigint, result: bigint | undefined): boolean {
    return valid ? result === value : result === undefined;
}

export function useBalance(valid: boolean, value: bigint): bigint {
    return balanceOr(parseBalance(valid, value), -1n);
}

function useBalance_ensures(valid: boolean, value: bigint, result: bigint): boolean {
    return result === (valid ? value : -1n);
}

function label(name: string | null): string {
    return name ?? "(none)";
}

function label_ensures(name: string | null, result: string): boolean {
    return name === null ? result === "(none)" : result === name;
}

// The right operand is evaluated only when the left one is undefined.
export function safeQuotient(a: bigint, b: bigint): bigint {
    const onZero = b === 0n ? 0n : undefined;
    return onZero ?? a / b;
}

function safeQuotient_ensures(a: bigint, b: bigint, result: bigint): boolean {
    return b === 0n ? result === 0n : result * b + a % b === a;
}
