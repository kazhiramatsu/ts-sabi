export function overwrite<T extends bigint>(x: T): T {
    return 1n as T;
}

export function replace<T extends string>(x: T): T {
    if (x) {
        return "a" as T;
    }
    return x;
}

export function forge<T extends object>(x: T): T {
    return 0n as unknown as T;
}

export function forget<T>(x: T | undefined): T {
    return x as T;
}

export function unchanged<T extends bigint>(x: T): T {
    return x as T;
}
