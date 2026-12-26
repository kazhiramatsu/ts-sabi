export function describe(x: null | undefined): string;
export function describe(x: bigint): bigint;
export function describe(x: object & unknown): string;
export function describe(x: unknown): string | bigint;
export function describe(x: unknown): string | bigint {
    if (typeof x === "bigint") {
        return x;
    }
    if (x === null || x === undefined) {
        return "missing";
    } else {
        return typeof x;
    }
}
