export function impossible<T extends never>(x: T): T {
    return 1n as unknown as T;
}

export function disjoint<T extends number & string>(x: T): T {
    return x;
}

export function optional<T extends never>(x: T | undefined): T | undefined {
    return x;
}

export function absentRight<T, U extends never>(x: T, y: U): T {
    return x;
}

export function present<T extends object, U extends never>(x: T, y: U | null): T {
    return x;
}
