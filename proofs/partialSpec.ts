// Each function satisfies its contract. Each contract accepts exactly
// one result, but three are unsafe on other well-typed candidates.
export function unit(negative: boolean): bigint {
    return negative ? -1n : 1n;
}

function unit_ensures(negative: boolean, result: bigint): boolean {
    const check = 1n / result;
    return result === (negative ? -1n : 1n) && check === result;
}

export function fixed(): number {
    return 0;
}

function fixed_ensures(result: number): boolean {
    const integer = BigInt(result);
    return Object.is(result, 0) && integer === 0n;
}

export function letter(): string {
    return "a";
}

function letter_ensures(result: string): boolean {
    return result[0] === "a" && result === "a";
}

export function safe(): bigint {
    return 1n;
}

function safe_ensures(result: bigint): boolean {
    return result === 1n && 1n / result === 1n;
}
