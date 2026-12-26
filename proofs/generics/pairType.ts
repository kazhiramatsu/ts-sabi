export function recover<T, U>(value: T | null, other: U): T | U {
    return value ?? other;
}

export function prefer<T extends string, U extends bigint>(x: T, y: U): U {
    return y;
}
