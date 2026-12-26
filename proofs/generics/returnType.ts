export function keep<T extends bigint>(value: T): T {
    return value;
}

export function orZero<T extends bigint>(x: T | undefined): T | bigint {
    return x ?? 0n;
}

export function filter<T extends string | bigint>(x: T): (T & string) | null {
    if (typeof x === "string") return x;
    return null;
}
