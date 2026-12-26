export function through<T extends bigint>(x: T): T {
    return wrap(x);
}

export function forged<T extends bigint>(x: T): T {
    return 1n as T;
}

export function wrap<U extends bigint>(value: U): U {
    return forged(value);
}

export function broad<A extends bigint>(x: A): bigint {
    return forged(x);
}

export function keep<T>(x: T): T {
    return x;
}
