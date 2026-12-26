export function first<T, U>(x: T, y: U): T {
    return x;
}

export function second<T extends string, U extends string>(x: T, y: U): T {
    if (x && y) return y as unknown as T;
    return x;
}
