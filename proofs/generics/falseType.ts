export function changed<T extends bigint>(x: T): T {
    return 1n as T;
}

export function keep<T extends string>(x: T): T {
    return x;
}
