export function route(text: string): string;
export function route(amount: bigint): bigint;
export function route(count: number | boolean): boolean;
export function route(handle: symbol | object): object | symbol;
export function route(missing: null | undefined): null;
export function route(value: unknown): unknown {
    if (typeof value === "number" || typeof value === "boolean") {
        return !!value;
    }
    if (value == null) {
        return null;
    }
    return value;
}
