// A verified implementation can leave behavior unspecified even for
// results whose type is a small finite set.
type Status = "start" | "end" | "lost";

export function initial(): Status {
    return "start";
}

function initial_ensures(result: Status): boolean {
    return result !== "lost";
}

export function missing(): bigint | undefined {
    return undefined;
}

function missing_ensures(result: bigint | undefined): boolean {
    return result === undefined || result === 0n;
}

type Item = { readonly id: bigint };

export function items(): readonly Item[] {
    return [];
}

function items_ensures(result: readonly Item[]): boolean {
    return result.length <= 1;
}

export function singleton(): readonly bigint[] {
    return [0n];
}

function singleton_ensures(result: readonly bigint[]): boolean {
    return result.length === 1;
}
