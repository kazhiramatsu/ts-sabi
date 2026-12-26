type Pair = { readonly n: bigint; readonly text: string };
type State = "idle" | "ready";

export function pair(n: bigint, text: string): Pair {
    return { n, text };
}

function pair_ensures(n: bigint, text: string, result: Pair): boolean {
    return result.n === n && result.text === text;
}

export function flip(state: State): State {
    return state === "idle" ? "ready" : "idle";
}

function flip_ensures(state: State, result: State): boolean {
    return state !== result;
}

export function maybe(b: boolean, x: bigint): bigint | undefined {
    if (b) return x;
    return undefined;
}

function maybe_ensures(b: boolean, x: bigint, result: bigint | undefined): boolean {
    return b ? result === x : result === undefined;
}

export function empty(): readonly bigint[] {
    return [];
}

function empty_ensures(result: readonly bigint[]): boolean {
    return result.length === 0;
}
