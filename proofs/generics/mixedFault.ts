export function swapped<T extends string, U extends string>(x: T, y: U): T {
    if (x && y) {
        return y as unknown as T;
    }
    return x;
}

export function overwrite<T extends bigint>(value: T): T {
    return 1n as T;
}

export function first<T, U>(x: T, y: U): T {
    return x;
}

export function unchanged<T>(value: T): T {
    return value;
}
