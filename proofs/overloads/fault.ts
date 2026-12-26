export function faulty(x: string): string;
export function faulty(x: bigint): bigint;
export function faulty(x: object): object;
export function faulty(x: null | undefined): number;
export function faulty(x: number | boolean): boolean;
export function faulty(x: symbol): symbol;
export function faulty(x: unknown): unknown {
    if (typeof x === "string" && !x) {
        return false;
    }
    if (typeof x === "bigint" && !x) {
        return "zero";
    }
    if (typeof x === "function") {
        return null;
    }
    if (x == null) {
        return -7n;
    }
    if (typeof x === "number" || typeof x === "boolean") {
        return !!x;
    }
    return x;
}
