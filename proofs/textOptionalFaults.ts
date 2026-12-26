// Missing properties return undefined, so this fallback is reachable.
export function found(text: string | null, index: number): string {
    return text?.[index] ?? "?";
}

function found_ensures(text: string | null, index: number, result: string): boolean {
    return text === null || result !== "?";
}

// A non-null receiver still evaluates the argument and can encounter 1n / 0n.
export function hazard(text: string | null, divisor: bigint): string {
    return text?.charAt(Number(1n / divisor)) ?? "";
}

function hazard_ensures(text: string | null, divisor: bigint, result: string): boolean {
    return true;
}
