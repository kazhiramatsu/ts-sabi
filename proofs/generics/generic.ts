export function identity<T>(x: T): T {
    return x;
}

export function asBig<T extends bigint | string>(x: T): (T & bigint) | null {
    if (typeof x === "bigint") {
        return x;
    }
    return null;
}

export function optional<T extends object>(x: T | undefined): T | undefined {
    return x;
}

export function classify<T extends string | number | object>(x: T): string {
    return typeof x;
}
