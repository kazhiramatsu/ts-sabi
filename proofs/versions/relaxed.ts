// Compare with ../partialSpec.ts. The bodies still return the same
// answers, but the first contract now also admits zero.
export function unit(negative: boolean): bigint {
    return negative ? -1n : 1n;
}

function unit_ensures(negative: boolean, result: bigint): boolean {
    return -1n <= result && result <= 1n;
}

export function fixed(): number {
    return 0;
}

function fixed_ensures(result: number): boolean {
    return Object.is(result, 0);
}

export function letter(): string {
    return "a";
}

function letter_ensures(result: string): boolean {
    return result === "a";
}

export function safe(): bigint {
    return 1n;
}

function safe_ensures(result: bigint): boolean {
    return result === 1n;
}
