export function pick(x: unknown): unknown;
export function pick(x: string | symbol): string;
export function pick(x: number): bigint;
export function pick(x: object): string;
export function pick(x: unknown): unknown {
    if (typeof x === "number" && !x) {
        return x;
    }
    if (typeof x === "number") {
        return 1n;
    }
    if (typeof x === "function") {
        return x;
    }
    return typeof x;
}
