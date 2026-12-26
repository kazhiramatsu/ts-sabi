export function through<T extends never>(x: T): T {
    return forced(x);
}

export function forced<T extends never>(x: T): T {
    return 1n as unknown as T;
}

export function reachable<T extends never>(x: T | null): T | null {
    return x;
}
