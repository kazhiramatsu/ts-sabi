export function swapped<T extends string, U extends string>(x: T, y: U): T {
    if (x && y) {
        return y as unknown as T;
    }
    return x;
}

export function lost<T extends bigint, U>(x: T | undefined, y: U): T {
    return (x ?? y) as T;
}

export function overlap<T extends bigint, U extends bigint>(x: T, y: U): T & U {
    return x as unknown as T & U;
}

export function keep<T, U>(x: T, y: U): T {
    return x;
}
