export function forwarded<T extends number>(x: T): T {
    return stabilize(x);
}

export function stabilize<T extends number>(x: T): T {
    if (x) {
        return x;
    }
    return 0 as T;
}

export function widened<T extends number>(x: T): number {
    return stabilize(x);
}
